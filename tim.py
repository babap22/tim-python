import os
import sys
import threading
import json
import re
import time
import subprocess 
import math
import random
import glob
from datetime import datetime
from io import BytesIO 
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest

# --- IMPORT THƯ VIỆN ---
try:
    import imageio_ffmpeg 
    from moviepy.editor import VideoFileClip 
except ImportError:
    print("Thiếu thư viện! Hãy chạy: pip install moviepy imageio-ffmpeg")
    sys.exit()

import tkinter as tk
from tkinter import filedialog, messagebox

# --- SETUP VLC ---
def setup_vlc():
    possible_paths = [r"C:\Program Files\VideoLAN\VLC", r"C:\Program Files (x86)\VideoLAN\VLC"]
    vlc_found = False
    for path in possible_paths:
        if os.path.exists(path):
            os.add_dll_directory(path)
            vlc_found = True
            break
    if not vlc_found:
        print("❌ LỖI: Không tìm thấy VLC 64-bit!")
        return False
    return True

if not setup_vlc():
    sys.exit()

import vlc 
import customtkinter as ctk
import requests
import pandas as pd 
from PIL import Image, ImageTk 

ctk.set_appearance_mode("System")
ctk.set_default_color_theme("blue")

# --- CẤU HÌNH ---
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR_NAME = "Data-Luu-Xoa"
DATA_DIR = os.path.join(BASE_DIR, DATA_DIR_NAME)

if not os.path.exists(DATA_DIR):
    try: os.makedirs(DATA_DIR)
    except: pass

CONFIG_FILE = os.path.join(DATA_DIR, "config.json")
FILE_HISTORY_TOTAL = os.path.join(DATA_DIR, "HISTORY_TOTAL.txt")
FILE_BLACKLIST = os.path.join(DATA_DIR, "BLACKLIST.txt")
FILE_DELETE_LOG = os.path.join(DATA_DIR, "Deleted_Log.xlsx")

MAX_CONCURRENT_DOWNLOADS = 3 
THUMB_SIZE = (160, 90) 
BELOW_NORMAL_PRIORITY_CLASS = 0x00004000 
FONT_NORMAL = ("Arial", 14)
FONT_BOLD = ("Arial", 14, "bold")
FONT_BIG_BOLD = ("Arial", 16, "bold")
DEFAULT_USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"

# --- LINK SHEET TỔNG CHỨA PASSWORD ---
MASTER_SHEET_ID = "1eP34A5zhjnZtY7D6Voxw8JJldfOKSN8M66VIlHfzYJk" 
MASTER_SHEET_URL = f"https://docs.google.com/spreadsheets/d/{MASTER_SHEET_ID}/export?format=csv"

class PexelsFinalV70(ctk.CTk):
    def __init__(self):
        super().__init__()

        self.title("Pexels Tool V70 - Ultimate Fixed (Preview & Delete)")
        self.geometry("1600x1000")
        
        # --- INIT DATA ---
        self.api_key_pexels = ""
        self.api_key_pixabay = "" 
        self.user_agent_str = DEFAULT_USER_AGENT
        self.sheet_url = ""
        self.download_folder = ""
        self.user_password = "" 
        self.remember_pass = False
        self.current_session_file = "" 
        self.is_authenticated = False 
        
        self.global_saved_ids = set()   
        self.global_deleted_ids = set() 
        self.session_saved_keywords = set() 
        
        self.raw_items = []      
        self.display_items = []  
        self.current_stt = 0     
        self.current_keyword = ""   
        self.selected_keyword = ""  
        self.current_page = 1    
        
        self.video_cache = {} 
        self.current_video_data = None 
        self.current_result_rows = [] 
        self.current_api_results = []
        self.id_to_widget_map = {}
        
        self.lbl_status = None
        self.lbl_current_file = None
        self.lbl_path_display = None 
        self.lbl_excel_display = None
        self.list_widgets = {} 
        self.is_dragging_slider = False
        
        self.thumb_executor = ThreadPoolExecutor(max_workers=8)

        # --- UI & LOAD ---
        self.build_ui()
        self.load_config()
        
        # --- VLC SETUP (Sau khi load config để lấy UA) ---
        ua_for_vlc = self.user_agent_str if self.user_agent_str else DEFAULT_USER_AGENT
        self.instance = vlc.Instance(
            "--no-xlib", 
            "--avcodec-hw=none", 
            "--vout=direct3d9", 
            "--network-caching=1000",
            f"--http-user-agent={ua_for_vlc}"
        ) 
        self.player = self.instance.media_player_new()
        
        self.download_semaphore = threading.Semaphore(MAX_CONCURRENT_DOWNLOADS)
        
        self.load_global_data() 
        self.generate_session_filename()
        self.create_placeholder_image() # Gọi hàm tạo ảnh placeholder
        
        self.update_slider_loop()

        # --- KEY BINDINGS ---
        self.bind("<space>", self.toggle_play_hotkey)
        self.bind("<Left>", lambda event: self.seek(-5000))
        self.bind("<Right>", lambda event: self.seek(5000))
        self.bind("<Return>", lambda event: self.action_save()) 
        self.bind("<Delete>", lambda event: self.action_delete())

        self.lock_ui() 

        if self.remember_pass and self.user_password:
            self.check_login_thread(silent_mode=True)

    # =========================================================================
    # CÁC HÀM QUAN TRỌNG (ĐƯA LÊN ĐẦU ĐỂ TRÁNH LỖI THIẾU HÀM)
    # =========================================================================
    
    def create_placeholder_image(self):
        global PLACEHOLDER_IMG
        img = Image.new('RGB', THUMB_SIZE, color='gray')
        PLACEHOLDER_IMG = ctk.CTkImage(img, size=THUMB_SIZE)

    def toggle_play_hotkey(self, event=None):
        self.toggle_play()

    def toggle_play(self):
        if self.player.is_playing(): self.player.pause()
        else: self.player.play()

    def stop(self): self.player.stop()
    def seek(self, ms): 
        if self.player.is_playing() or self.player.get_time() > 0:
            current = self.player.get_time()
            self.player.set_time(max(0, current + ms))

    # --- PREVIEW VIDEO ---
    def preview_video(self, vid_data, row_widget=None):
        if row_widget:
            for r in getattr(self, 'current_result_rows', []): 
                try: r.configure(fg_color="transparent") 
                except: pass
            try: row_widget.configure(fg_color=["#d1e7dd", "#198754"]) 
            except: pass
        self.current_video_data = vid_data
        files = vid_data['video_files']
        if not files: return
        
        # Chọn chất lượng tốt nhất để preview (ưu tiên HD)
        best = files[0]
        hd = [f for f in files if f['width'] and f['width'] >= 1280]
        if hd: best = sorted(hd, key=lambda x: x['width'])[0] 
        
        self.stop()
        media = self.instance.media_new(best['link'])
        self.player.set_media(media)
        self.player.set_hwnd(self.video_canvas.winfo_id())
        self.player.play()
        
        # Cập nhật trạng thái nút
        is_saved = str(vid_data['id']) in self.global_saved_ids
        if is_saved:
            self.btn_save.configure(state="disabled", text="VIDEO ĐÃ LƯU", fg_color="gray")
        else:
            self.btn_save.configure(state="normal", text="💾 LƯU & TẢI (Enter)", fg_color="green")
        self.btn_delete.configure(state="normal", text=f"🗑 XÓA (Del)")
        self.focus_set()

    # --- ACTION DELETE ---
    def action_delete(self):
        if self.current_video_data:
            self.delete_video_data(self.current_video_data)
            self.btn_save.configure(state="disabled")
            self.btn_delete.configure(state="disabled", text="ĐÃ XÓA")
            self.stop()
            # Xóa dòng visual
            vid_id = str(self.current_video_data['id'])
            if vid_id in self.id_to_widget_map:
                try:
                    self.id_to_widget_map[vid_id].destroy()
                    del self.id_to_widget_map[vid_id]
                except: pass

    def fast_delete(self, vid_data, row_widget):
        self.delete_video_data(vid_data)
        row_widget.destroy()

    def delete_video_data(self, data):
        new_df = pd.DataFrame([{"ID Video": data['id'], "Từ khóa": self.current_keyword, "Thời gian": datetime.now().strftime("%Y-%m-%d %H:%M:%S")}])
        if os.path.exists(FILE_DELETE_LOG):
             try: pd.concat([pd.read_excel(FILE_DELETE_LOG), new_df], ignore_index=True).to_excel(FILE_DELETE_LOG, index=False)
             except: new_df.to_excel(FILE_DELETE_LOG, index=False)
        else:
            new_df.to_excel(FILE_DELETE_LOG, index=False)
        self.append_to_blacklist(str(data['id']))

    # --- ACTION SAVE ---
    def action_save(self):
        if self.current_video_data and str(self.btn_save.cget("state")) != "disabled": 
            def safe_stop_and_save():
                self.player.stop() 
                self.after(0, lambda: self.save_and_download(self.current_video_data))
            self.btn_save.configure(state="disabled", text="ĐANG XỬ LÝ...", fg_color="gray")
            self.btn_delete.configure(state="disabled")
            threading.Thread(target=safe_stop_and_save, daemon=True).start()

    def fast_save(self, vid_data, row_widget):
        self.save_and_download(vid_data)
        row_widget.destroy()

    # =========================================================================

    def build_ui(self):
        self.grid_columnconfigure(0, weight=1) 
        self.grid_columnconfigure(1, weight=5) 
        self.grid_columnconfigure(2, weight=4) 
        self.grid_rowconfigure(4, weight=1) 

        # === ROW 0: AUTH HEADER ===
        self.frame_header = ctk.CTkFrame(self)
        self.frame_header.grid(row=0, column=0, columnspan=3, padx=10, pady=(5,5), sticky="ew")

        ctk.CTkLabel(self.frame_header, text="🔑 Pass:", text_color="red", font=FONT_BOLD).pack(side="left", padx=5)
        self.entry_pass = ctk.CTkEntry(self.frame_header, width=100, show="*", font=FONT_NORMAL) 
        self.entry_pass.pack(side="left", padx=5)
        self.entry_pass.bind("<Return>", lambda event: self.check_login_thread(silent_mode=False))
        
        self.var_remember = tk.BooleanVar(value=False)
        self.chk_remember = ctk.CTkCheckBox(self.frame_header, text="Lưu", variable=self.var_remember, width=50, font=FONT_NORMAL, checkbox_width=20, checkbox_height=20)
        self.chk_remember.pack(side="left", padx=5)

        self.btn_login = ctk.CTkButton(self.frame_header, text="Đăng Nhập", fg_color="#E67E22", width=80, font=FONT_BOLD, command=lambda: self.check_login_thread(silent_mode=False))
        self.btn_login.pack(side="left", padx=5)

        tk.Frame(self.frame_header, width=2, bg="gray").pack(side="left", fill="y", padx=10, pady=5)
        
        # --- API INPUTS ---
        ctk.CTkLabel(self.frame_header, text="Pexels:", font=FONT_NORMAL).pack(side="left", padx=2)
        self.entry_api = ctk.CTkEntry(self.frame_header, width=130, font=FONT_NORMAL) 
        self.entry_api.pack(side="left", padx=2)

        ctk.CTkLabel(self.frame_header, text="Pixabay:", font=FONT_NORMAL).pack(side="left", padx=2)
        self.entry_api_pixabay = ctk.CTkEntry(self.frame_header, width=130, font=FONT_NORMAL) 
        self.entry_api_pixabay.pack(side="left", padx=2)

        ctk.CTkLabel(self.frame_header, text="UA:", font=FONT_NORMAL).pack(side="left", padx=2)
        self.entry_ua = ctk.CTkEntry(self.frame_header, width=130, placeholder_text="User Agent...", font=FONT_NORMAL)
        self.entry_ua.pack(side="left", padx=2)
        
        self.entry_sheet = ctk.CTkEntry(self.frame_header, placeholder_text="Link Google Sheet...", width=250, font=FONT_NORMAL)
        self.entry_sheet.pack(side="left", padx=5)

        self.btn_load = ctk.CTkButton(self.frame_header, text="Tải Dữ Liệu", fg_color="green", width=100, font=FONT_BOLD, command=self.save_config_and_load_sheet)
        self.btn_load.pack(side="left", padx=5)
        
        self.lbl_status = ctk.CTkLabel(self.frame_header, text="🔒 Vui lòng nhập Pass", text_color="red", font=FONT_BOLD)
        self.lbl_status.pack(side="right", padx=10)
        
        # === ROW 1: PATH DISPLAY ===
        self.frame_path = ctk.CTkFrame(self, fg_color="transparent")
        self.frame_path.grid(row=1, column=0, columnspan=3, padx=10, pady=(0,5), sticky="ew")
        
        self.lbl_path_display = ctk.CTkLabel(self.frame_path, text="Thư mục lưu: Chưa chọn", font=("Arial", 12, "italic"), text_color="gray30")
        self.lbl_path_display.pack(side="left", padx=10)

        self.lbl_excel_display = ctk.CTkLabel(self.frame_path, text="File Excel: Đang tạo...", font=("Arial", 12, "bold"), text_color="green")
        self.lbl_excel_display.pack(side="left", padx=30)

        # === ROW 2: CONFIG FILTER ===
        self.container_controls = ctk.CTkFrame(self, fg_color="transparent")
        self.container_controls.grid(row=2, column=0, columnspan=3, padx=10, pady=(0,5), sticky="ew")

        # --- Dòng Filter 1 ---
        self.frame_filters_row1 = ctk.CTkFrame(self.container_controls, fg_color=("gray90", "gray20"))
        self.frame_filters_row1.pack(fill="x", pady=2)

        ctk.CTkLabel(self.frame_filters_row1, text="🔍:", font=FONT_BOLD, text_color="orange").pack(side="left", padx=2)
        self.var_hide_saved = tk.BooleanVar(value=True)
        self.chk_hide_saved = ctk.CTkCheckBox(self.frame_filters_row1, text="Ẩn Đã Lưu", variable=self.var_hide_saved, width=100, font=FONT_NORMAL,
                                              checkbox_width=20, checkbox_height=20, text_color="red", 
                                              command=self.on_filter_change) 
        self.chk_hide_saved.pack(side="left", padx=5)

        tk.Frame(self.frame_filters_row1, width=2, bg="gray").pack(side="left", fill="y", padx=5, pady=5)

        self.filter_orientation = ctk.CTkOptionMenu(self.frame_filters_row1, values=["Ngang (Landscape)", "Dọc (Portrait)", "Vuông (Square)"], width=110, font=FONT_NORMAL)
        self.filter_orientation.set("Ngang (Landscape)")
        self.filter_orientation.pack(side="left", padx=2)

        ctk.CTkLabel(self.frame_filters_row1, text="Người:", font=FONT_NORMAL).pack(side="left", padx=2)
        self.filter_people = ctk.CTkOptionMenu(self.frame_filters_row1, values=["Mặc định", "Không người", "1 người", "Đám đông"], width=110, font=FONT_NORMAL)
        self.filter_people.set("Không người") 
        self.filter_people.pack(side="left", padx=2)
        
        self.btn_p_minus = ctk.CTkButton(self.frame_filters_row1, text="-", width=30, fg_color="#444", font=FONT_BOLD, command=self.decrease_people)
        self.btn_p_minus.pack(side="left", padx=1)
        self.entry_people = ctk.CTkEntry(self.frame_filters_row1, width=40, justify="center", font=FONT_BOLD)
        self.entry_people.insert(0, "0") 
        self.entry_people.pack(side="left", padx=1)
        self.btn_p_plus = ctk.CTkButton(self.frame_filters_row1, text="+", width=30, fg_color="#444", font=FONT_BOLD, command=self.increase_people)
        self.btn_p_plus.pack(side="left", padx=1)
        
        tk.Frame(self.frame_filters_row1, width=2, bg="gray").pack(side="left", fill="y", padx=5, pady=5)

        ctk.CTkLabel(self.frame_filters_row1, text="Folder:", text_color="#4da6ff", font=FONT_BOLD).pack(side="left", padx=2)
        self.entry_subfolder = ctk.CTkEntry(self.frame_filters_row1, width=80, font=FONT_NORMAL)
        self.entry_subfolder.pack(side="left", padx=2)
        self.entry_subfolder.insert(0, datetime.now().strftime("%d-%m"))
        
        tk.Frame(self.frame_filters_row1, width=2, bg="gray").pack(side="left", fill="y", padx=5, pady=5)
        self.btn_random = ctk.CTkButton(self.frame_filters_row1, text="Random & Copy", fg_color="purple", width=120, font=FONT_BOLD, command=self.random_shuffle_list)
        self.btn_random.pack(side="left", padx=5)

        # --- Dòng Filter 2 ---
        self.frame_filters_row2 = ctk.CTkFrame(self.container_controls, fg_color=("gray90", "gray20"))
        self.frame_filters_row2.pack(fill="x", pady=2)

        self.var_prefix = tk.BooleanVar(value=True) 
        self.chk_prefix = ctk.CTkCheckBox(self.frame_filters_row2, text="Add Name", variable=self.var_prefix, width=80, font=FONT_NORMAL, checkbox_width=20, checkbox_height=20)
        self.chk_prefix.pack(side="left", padx=5)

        self.var_thumb = tk.BooleanVar(value=True) 
        self.chk_thumb = ctk.CTkCheckBox(self.frame_filters_row2, text="Jpg", variable=self.var_thumb, width=50, font=FONT_NORMAL, checkbox_width=20, checkbox_height=20, text_color="purple")
        self.chk_thumb.pack(side="left", padx=5)

        tk.Frame(self.frame_filters_row2, width=2, bg="gray").pack(side="left", fill="y", padx=5, pady=5)

        ctk.CTkLabel(self.frame_filters_row2, text="Cắt:", text_color="#4da6ff", font=FONT_BOLD).pack(side="left", padx=2)
        self.btn_minus = ctk.CTkButton(self.frame_filters_row2, text="-", width=30, fg_color="#555", font=FONT_BOLD, command=self.decrease_split)
        self.btn_minus.pack(side="left", padx=1)
        self.entry_split = ctk.CTkEntry(self.frame_filters_row2, width=40, justify="center", font=FONT_BOLD)
        self.entry_split.insert(0, "5") 
        self.entry_split.pack(side="left", padx=1)
        self.btn_plus = ctk.CTkButton(self.frame_filters_row2, text="+", width=30, fg_color="#555", font=FONT_BOLD, command=self.increase_split)
        self.btn_plus.pack(side="left", padx=1)
        ctk.CTkLabel(self.frame_filters_row2, text="s", font=FONT_NORMAL).pack(side="left", padx=1)

        tk.Frame(self.frame_filters_row2, width=2, bg="gray").pack(side="left", fill="y", padx=5, pady=5)

        self.entry_min = ctk.CTkEntry(self.frame_filters_row2, width=50, placeholder_text="Min", font=FONT_NORMAL)
        self.entry_min.pack(side="left", padx=2)
        ctk.CTkLabel(self.frame_filters_row2, text="-", font=FONT_BOLD).pack(side="left")
        self.entry_max = ctk.CTkEntry(self.frame_filters_row2, width=50, placeholder_text="Max", font=FONT_NORMAL)
        self.entry_max.pack(side="left", padx=2)
        self.btn_refresh = ctk.CTkButton(self.frame_filters_row2, text="Load", fg_color="darkred", width=60, font=FONT_BOLD, command=self.refresh_search)
        self.btn_refresh.pack(side="left", padx=5)

        tk.Frame(self.frame_filters_row2, width=2, bg="gray").pack(side="left", fill="y", padx=5, pady=5)

        ctk.CTkLabel(self.frame_filters_row2, text="Tải:", font=FONT_NORMAL).pack(side="left", padx=2)
        self.dl_quality_var = ctk.CTkOptionMenu(self.frame_filters_row2, values=["4K", "2K", "FHD", "HD"], width=80, font=FONT_NORMAL)
        self.dl_quality_var.set("FHD")
        self.dl_quality_var.pack(side="left", padx=2)

        ctk.CTkLabel(self.frame_filters_row2, text="Cắt:", font=FONT_NORMAL, text_color="green").pack(side="left", padx=2)
        self.out_quality_var = ctk.CTkOptionMenu(self.frame_filters_row2, values=["4K", "2K", "FHD", "HD"], width=80, font=FONT_NORMAL)
        self.out_quality_var.set("FHD")
        self.out_quality_var.pack(side="left", padx=2)

        ctk.CTkLabel(self.frame_filters_row2, text="FPS:", font=FONT_NORMAL).pack(side="left", padx=2)
        self.fps_var = ctk.CTkOptionMenu(self.frame_filters_row2, values=["60", "30"], width=70, font=FONT_NORMAL)
        self.fps_var.set("30")
        self.fps_var.pack(side="left", padx=2)

        self.btn_folder_dl = ctk.CTkButton(self.frame_filters_row2, text="Vị trí Lưu", width=90, fg_color="#555", font=FONT_BOLD, command=self.choose_download_folder)
        self.btn_folder_dl.pack(side="left", padx=5)
        self.btn_open_dl = ctk.CTkButton(self.frame_filters_row2, text="Open", width=60, fg_color="#333", font=FONT_BOLD, command=lambda: self.open_folder(self.download_folder))
        self.btn_open_dl.pack(side="left", padx=1)

        # === MAIN COLUMNS ===
        self.frame_col1 = ctk.CTkFrame(self)
        self.frame_col1.grid(row=4, column=0, padx=(10, 5), pady=10, sticky="nsew")
        ctk.CTkLabel(self.frame_col1, text="1. Danh Sách", font=FONT_BIG_BOLD).pack(pady=5)
        self.scroll_animals = ctk.CTkScrollableFrame(self.frame_col1)
        self.scroll_animals.pack(fill="both", expand=True, padx=5, pady=5)
        self.scroll_animals.grid_columnconfigure(0, weight=1)
        self.scroll_animals.grid_columnconfigure(1, weight=0)

        self.frame_col2 = ctk.CTkFrame(self)
        self.frame_col2.grid(row=4, column=1, padx=5, pady=10, sticky="nsew")
        
        # HEADER CỘT 2
        self.lbl_col2_title = ctk.CTkLabel(self.frame_col2, text="2. Kết Quả Video", font=FONT_BIG_BOLD)
        self.lbl_col2_title.pack(pady=(5,0))
        
        # --- SUB SEARCH BAR ---
        self.frame_sub_search = ctk.CTkFrame(self.frame_col2, fg_color="transparent")
        self.frame_sub_search.pack(fill="x", padx=5, pady=5)
        self.entry_sub_search = ctk.CTkEntry(self.frame_sub_search, placeholder_text="Tìm từ khóa khác...", width=160, font=FONT_NORMAL)
        self.entry_sub_search.pack(side="left", padx=2)
        self.entry_sub_search.bind("<Return>", lambda event: self.on_sub_search())
        
        self.btn_sub_find = ctk.CTkButton(self.frame_sub_search, text="Tìm", width=50, font=FONT_BOLD, command=self.on_sub_search)
        self.btn_sub_find.pack(side="left", padx=2)
        self.btn_sub_refresh = ctk.CTkButton(self.frame_sub_search, text="Refresh", width=60, fg_color="#555", font=FONT_BOLD, command=self.on_sub_refresh)
        self.btn_sub_refresh.pack(side="left", padx=2)
        
        ctk.CTkLabel(self.frame_sub_search, text=" | ", font=FONT_BOLD).pack(side="left")
        self.filter_sort = ctk.CTkOptionMenu(self.frame_sub_search, values=["Mặc định", "Mới nhất"], width=110, font=FONT_NORMAL, command=lambda x: self.on_filter_change())
        self.filter_sort.set("Mặc định")
        self.filter_sort.pack(side="left", padx=2)

        self.scroll_videos = ctk.CTkScrollableFrame(self.frame_col2)
        self.scroll_videos.pack(fill="both", expand=True, padx=5, pady=5)

        self.frame_col3 = ctk.CTkFrame(self)
        self.frame_col3.grid(row=4, column=2, padx=(5, 10), pady=10, sticky="nsew")
        ctk.CTkLabel(self.frame_col3, text="3. Preview", font=FONT_BIG_BOLD).pack(pady=5)
        
        self.video_canvas = tk.Canvas(self.frame_col3, bg="black", highlightthickness=0)
        self.video_canvas.pack(fill="both", expand=True, padx=10, pady=(0, 0))
        self.video_canvas.bind("<Button-1>", self.toggle_play_hotkey)

        self.slider_seek = ctk.CTkSlider(self.frame_col3, from_=0, to=100, command=self.on_slider_drag)
        self.slider_seek.set(0) 
        self.slider_seek.pack(fill="x", padx=10, pady=(5, 0))
        self.slider_seek.bind("<ButtonRelease-1>", self.on_slider_release)
        self.slider_seek.bind("<Button-1>", self.on_slider_click)

        self.frame_controls = ctk.CTkFrame(self.frame_col3, height=40, fg_color="transparent")
        self.frame_controls.pack(fill="x", padx=10, pady=5)
        
        ctk.CTkButton(self.frame_controls, text="⏪ -5s", width=100, font=FONT_BOLD, command=lambda: self.seek(-5000)).pack(side="left", padx=5)
        ctk.CTkButton(self.frame_controls, text="⏯ Play/Pause", width=160, font=FONT_BOLD, command=self.toggle_play).pack(side="left", padx=5)
        ctk.CTkButton(self.frame_controls, text="+5s ⏩", width=100, font=FONT_BOLD, command=lambda: self.seek(5000)).pack(side="left", padx=5)
        
        self.btn_save = ctk.CTkButton(self.frame_col3, text="💾 LƯU & TẢI (Enter)", state="disabled", height=60, fg_color="green", font=FONT_BIG_BOLD, command=self.action_save)
        self.btn_save.pack(fill="x", padx=20, pady=5)
        self.btn_delete = ctk.CTkButton(self.frame_col3, text="🗑 XÓA (Del)", state="disabled", height=50, fg_color="darkred", font=FONT_BOLD, command=self.action_delete)
        self.btn_delete.pack(fill="x", padx=20, pady=5)

    # --- HELPER: GET HEADERS ---
    def get_headers(self):
        ua = self.entry_ua.get().strip()
        if not ua: ua = DEFAULT_USER_AGENT
        return {'User-Agent': ua}

    # --- SUB SEARCH LOGIC ---
    def on_sub_search(self):
        keyword = self.entry_sub_search.get().strip()
        if not keyword:
            messagebox.showwarning("Lỗi", "Vui lòng nhập từ khóa!")
            return
        self.current_keyword = keyword
        self.lbl_col2_title.configure(text=f"2. Kết Quả: {keyword} (Tìm riêng)")
        if keyword in self.video_cache: del self.video_cache[keyword]
        self.safe_update_status(f"Đang tìm '{keyword}'...", "orange")
        threading.Thread(target=self.run_search, args=(keyword, 1), daemon=True).start()

    def on_sub_refresh(self):
        if not self.selected_keyword:
            messagebox.showinfo("Info", "Chưa chọn từ khóa nào từ danh sách chính.")
            return
        self.current_keyword = self.selected_keyword
        self.entry_sub_search.delete(0, "end")
        self.select_animal(self.selected_keyword, self.current_stt)

    # --- RANDOM ---
    def random_shuffle_list(self):
        if not self.raw_items:
            messagebox.showwarning("Cảnh báo", "Danh sách trống!")
            return
        self.video_cache = {}
        random.shuffle(self.raw_items)
        for i, item in enumerate(self.raw_items, 1): item['stt'] = i
        self.sort_and_update_list()
        try:
            # Copy Tên (Bao gồm cả phần trong ngoặc nếu có)
            text_to_copy = "\n".join([item['display'] for item in self.raw_items])
            self.clipboard_clear(); self.clipboard_append(text_to_copy); self.update() 
            messagebox.showinfo("Random Thành Công", "Đã xáo trộn và copy vào Clipboard.")
            top_3 = self.display_items[:3] if len(self.display_items) >= 3 else self.display_items
            if top_3: threading.Thread(target=self.preload_w, args=(top_3,), daemon=True).start()
        except Exception as e: messagebox.showerror("Lỗi", f"Có lỗi xảy ra: {e}")

    # --- BUTTON LOGIC ---
    def on_filter_change(self):
        self.sort_and_update_list() 
        if self.current_api_results:
            self.display_results(self.current_api_results, is_append=False, is_reload=True) 

    def increase_split(self):
        try:
            current = int(self.entry_split.get()); self.entry_split.delete(0, "end"); self.entry_split.insert(0, str(current + 1))
        except: self.entry_split.delete(0, "end"); self.entry_split.insert(0, "5")
    def decrease_split(self):
        try:
            current = int(self.entry_split.get())
            if current > 1: self.entry_split.delete(0, "end"); self.entry_split.insert(0, str(current - 1))
        except: self.entry_split.delete(0, "end"); self.entry_split.insert(0, "5")

    def increase_people(self):
        try:
            current = int(self.entry_people.get()); self.entry_people.delete(0, "end"); self.entry_people.insert(0, str(current + 1))
        except: self.entry_people.delete(0, "end"); self.entry_people.insert(0, "0")
    def decrease_people(self):
        try:
            current = int(self.entry_people.get())
            if current > 0: self.entry_people.delete(0, "end"); self.entry_people.insert(0, str(current - 1))
        except: self.entry_people.delete(0, "end"); self.entry_people.insert(0, "0")

    def choose_download_folder(self):
        folder = filedialog.askdirectory(title="Chọn nơi lưu Video")
        if folder: 
            self.download_folder = folder; self.save_config(); self.lbl_path_display.configure(text=f"Đang lưu tại: {self.download_folder}", text_color="blue")
    def open_folder(self, path):
        if path and os.path.exists(path): os.startfile(path)

    # --- SECURITY LOGIC ---
    def lock_ui(self):
        self.is_authenticated = False
        self.entry_api.configure(state="disabled"); self.entry_api_pixabay.configure(state="disabled"); self.entry_sheet.configure(state="disabled"); self.btn_load.configure(state="disabled")
        self.lbl_status.configure(text="🔒 BỊ KHÓA: Vui lòng nhập Pass", text_color="red")
    def unlock_ui(self, silent=False):
        self.is_authenticated = True
        self.entry_api.configure(state="normal"); self.entry_api_pixabay.configure(state="normal"); self.entry_sheet.configure(state="normal"); self.btn_load.configure(state="normal")
        self.lbl_status.configure(text="✅ Đăng nhập OK", text_color="green")
        if not silent: messagebox.showinfo("Thành công", "Đăng nhập thành công!")
        self.save_config()
    def check_login_thread(self, silent_mode=False): threading.Thread(target=lambda: self.check_login_process(silent_mode), daemon=True).start()
    def check_login_process(self, silent_mode=False):
        user_pass = self.entry_pass.get().strip()
        if not user_pass:
            if not silent_mode: messagebox.showwarning("Lỗi", "Vui lòng nhập mật khẩu!"); return
        if not silent_mode: self.lbl_status.configure(text="⏳ Đang check Pass...", text_color="orange")
        try:
            df = pd.read_csv(MASTER_SHEET_URL, header=None, dtype=str)
            if not df.empty:
                valid_passwords = df.iloc[:, 0].dropna().str.strip().tolist()
                if user_pass in valid_passwords: self.after(0, lambda: self.unlock_ui(silent_mode))
                else:
                    self.after(0, lambda: self.lbl_status.configure(text="❌ Sai mật khẩu!", text_color="red"))
                    if not silent_mode: self.after(0, lambda: messagebox.showerror("Thất bại", "Mật khẩu không đúng!"))
            else:
                if not silent_mode: self.after(0, lambda: messagebox.showerror("Lỗi", "Sheet mật khẩu trống."))
        except Exception as e:
            if not silent_mode: self.after(0, lambda: messagebox.showerror("Lỗi Mạng", "Không thể kết nối."))
            self.after(0, lambda: self.lbl_status.configure(text="❌ Lỗi kết nối", text_color="red"))

    # --- CONFIG ---
    def load_config(self):
        if os.path.exists(CONFIG_FILE):
            try:
                with open(CONFIG_FILE, "r") as f:
                    data = json.load(f)
                    self.api_key_pexels = data.get("api_key", "")
                    self.api_key_pixabay = data.get("api_key_pixabay", "")
                    self.user_agent_str = data.get("user_agent", DEFAULT_USER_AGENT)
                    self.sheet_url = data.get("sheet_url", "")
                    self.download_folder = data.get("download_folder", "")
                    self.remember_pass = data.get("remember_pass", False)
                    saved_pass = data.get("user_password", "")
                    if self.api_key_pexels: self.entry_api.insert(0, self.api_key_pexels)
                    if self.api_key_pixabay: self.entry_api_pixabay.insert(0, self.api_key_pixabay)
                    if self.user_agent_str: 
                        self.entry_ua.delete(0, "end")
                        self.entry_ua.insert(0, self.user_agent_str)
                    if self.sheet_url: self.entry_sheet.insert(0, self.sheet_url)
                    if self.remember_pass: self.var_remember.set(True); self.entry_pass.insert(0, saved_pass); self.user_password = saved_pass
                    else: self.var_remember.set(False)
                    if self.download_folder: self.lbl_path_display.configure(text=f"Đang lưu tại: {self.download_folder}", text_color="blue")
            except: pass
    def load_global_data(self):
        if os.path.exists(FILE_HISTORY_TOTAL):
            try:
                with open(FILE_HISTORY_TOTAL, "r") as f:
                    for line in f: self.global_saved_ids.add(line.strip())
            except: pass
        if os.path.exists(FILE_BLACKLIST):
            try:
                with open(FILE_BLACKLIST, "r") as f:
                    for line in f: self.global_deleted_ids.add(line.strip())
            except: pass
    def generate_session_filename(self):
        today = datetime.now().strftime("%d-%m")
        base_name = f"link-da-luu-{today}.xlsx"
        # --- FIX: DÙNG DATA_DIR ---
        self.current_session_file = os.path.join(DATA_DIR, base_name)
        
        if os.path.exists(self.current_session_file):
            i = 1
            while True:
                new_name = f"link-da-luu-{today}-{i}.xlsx"
                new_path = os.path.join(DATA_DIR, new_name)
                if not os.path.exists(new_path):
                    self.current_session_file = new_path
                    break
                i += 1
        abs_path = os.path.abspath(self.current_session_file)
        if self.lbl_excel_display: self.lbl_excel_display.configure(text=f"File Excel: {abs_path}", text_color="green")
        if not os.path.exists(self.current_session_file):
            df = pd.DataFrame(columns=["STT", "Từ khóa", "ID Pexels", "Tác giả", "Link Gốc"])
            df.to_excel(self.current_session_file, index=False)
    def append_to_global_history(self, vid_id):
        self.global_saved_ids.add(str(vid_id))
        with open(FILE_HISTORY_TOTAL, "a") as f: f.write(f"{vid_id}\n")
    def append_to_blacklist(self, vid_id):
        self.global_deleted_ids.add(str(vid_id))
        with open(FILE_BLACKLIST, "a") as f: f.write(f"{vid_id}\n")
    def save_config(self):
        is_remember = self.var_remember.get()
        pass_to_save = self.entry_pass.get().strip() if is_remember else ""
        data = {
            "api_key": self.api_key_pexels, "api_key_pixabay": self.api_key_pixabay,
            "user_agent": self.entry_ua.get().strip(),
            "sheet_url": self.sheet_url, "download_folder": self.download_folder,
            "remember_pass": is_remember, "user_password": pass_to_save
        }
        with open(CONFIG_FILE, "w") as f: json.dump(data, f)
    def safe_update_status(self, text, color="blue"):
        if self.lbl_status: 
            try: self.lbl_status.configure(text=text, text_color=color)
            except: pass
    def safe_update_list_widget(self, keyword, text, color="blue"):
        if keyword in self.list_widgets and self.list_widgets[keyword]['lbl']:
            try: self.list_widgets[keyword]['lbl'].configure(text=text, text_color=color)
            except: pass
    
    # --- SLIDER ---
    def update_slider_loop(self):
        if self.player.is_playing() and not self.is_dragging_slider:
            length = self.player.get_length()
            current = self.player.get_time()
            if length > 0: self.slider_seek.set((current / length) * 100)
        self.after(500, self.update_slider_loop)
    def on_slider_click(self, event): self.is_dragging_slider = True 
    def on_slider_drag(self, value): self.is_dragging_slider = True 
    def on_slider_release(self, event):
        val = self.slider_seek.get()
        length = self.player.get_length()
        if length > 0: target_ms = int((val / 100) * length); self.player.set_time(target_ms)
        self.is_dragging_slider = False 

    # --- SHEET & PEXELS ---
    def save_config_and_load_sheet(self):
        if not self.is_authenticated: messagebox.showwarning("Chưa Đăng Nhập", "Vui lòng đăng nhập trước!"); return
        self.api_key_pexels = self.entry_api.get().strip(); 
        self.api_key_pixabay = self.entry_api_pixabay.get().strip(); 
        self.sheet_url = self.entry_sheet.get().strip(); 
        self.save_config()
        if not self.sheet_url: messagebox.showwarning("Thiếu thông tin", "Nhập Link Sheet!"); return
        if not self.api_key_pexels and not self.api_key_pixabay:
            messagebox.showwarning("Thiếu API", "Vui lòng nhập ít nhất 1 API Key.")
            return

        self.session_saved_keywords.clear()
        self.video_cache = {}
        threading.Thread(target=self.process_sheet, daemon=True).start()
    def process_sheet(self):
        try:
            self.safe_update_status("Đang tải dữ liệu...", "orange")
            match = re.search(r'/d/([a-zA-Z0-9-_]+)', self.sheet_url)
            if not match: return
            csv_url = f"https://docs.google.com/spreadsheets/d/{match.group(1)}/export?format=csv"
            df = pd.read_csv(csv_url)
            if 'Name' not in df.columns: return
            names = df['Name'].dropna().tolist()
            self.raw_items = []
            # --- DUAL LANGUAGE LOGIC ---
            for i, name in enumerate(names, 1):
                raw_name = str(name).strip()
                match_lang = re.match(r"^(.*?)\s*\((.*)\)$", raw_name)
                if match_lang:
                    real_name = match_lang.group(1).strip()
                    display_name = raw_name
                else:
                    real_name = raw_name
                    display_name = raw_name
                self.raw_items.append({"stt": i, "name": real_name, "display": display_name})
            
            self.safe_update_status("Sẵn sàng.", "green")
            self.after(0, self.sort_and_update_list)
            self.after(200, lambda: self.start_preload(5))
        except Exception as e: self.after(0, lambda: self.safe_update_status(f"Lỗi tải Sheet: {e}", "red"))
    def sort_and_update_list(self):
        pending = []; completed = []
        for item in self.raw_items:
            if item['name'] in self.session_saved_keywords: completed.append(item)
            else: pending.append(item)
        if self.var_hide_saved.get(): self.display_items = pending 
        else: self.display_items = pending + completed
        self.update_list_ui()
    def update_list_ui(self):
        for w in self.scroll_animals.winfo_children(): w.destroy()
        self.list_widgets = {} 
        for i, item in enumerate(self.display_items):
            name = item['name']; display = item['display']; stt_goc = item['stt']
            is_done = name in self.session_saved_keywords; is_active = (name == self.selected_keyword)
            if is_active: fg_col, text_col = "orange", "black"
            elif is_done: fg_col, text_col = "darkred", "white"
            else: fg_col, text_col = "transparent", ("gray10", "gray90")
            btn = ctk.CTkButton(self.scroll_animals, text=f"{stt_goc}. {display}", anchor="w", fg_color=fg_col, text_color=text_col, border_width=1, border_color="gray50", font=FONT_NORMAL, command=lambda n=name, i=stt_goc: self.select_animal(n, i))
            btn.grid(row=i, column=0, sticky="ew", padx=2, pady=2)
            
            # --- NÚT REFRESH (NEW V64) ---
            btn_ref = ctk.CTkButton(self.scroll_animals, text="🔄", width=30, fg_color="#555", font=("Arial", 12), command=lambda s=stt_goc: self.refresh_single_keyword_thread(s))
            btn_ref.grid(row=i, column=1, padx=2, pady=2)

            status_text = "✅ Xong" if is_done else ""
            lbl_status = ctk.CTkLabel(self.scroll_animals, text=status_text, width=120, anchor="e", text_color="green" if is_done else "gray")
            lbl_status.grid(row=i, column=2, sticky="e", padx=5, pady=2)
            self.list_widgets[name] = {"btn": btn, "lbl": lbl_status}
    
    def refresh_single_keyword_thread(self, stt):
        threading.Thread(target=lambda: self.refresh_single_keyword(stt), daemon=True).start()

    def refresh_single_keyword(self, stt):
        try:
            self.safe_update_status(f"Đang cập nhật dòng {stt}...", "orange")
            match = re.search(r'/d/([a-zA-Z0-9-_]+)', self.sheet_url)
            if not match: return
            csv_url = f"https://docs.google.com/spreadsheets/d/{match.group(1)}/export?format=csv"
            df = pd.read_csv(csv_url)
            
            index = stt - 1
            if 0 <= index < len(df):
                raw_name = str(df.iloc[index]['Name']).strip()
                match_lang = re.match(r"^(.*?)\s*\((.*)\)$", raw_name)
                if match_lang:
                    real_name = match_lang.group(1).strip()
                    display_name = raw_name
                else:
                    real_name = raw_name
                    display_name = raw_name

                for item in self.raw_items:
                    if item['stt'] == stt:
                        item['name'] = real_name
                        item['display'] = display_name
                        break
                
                self.after(0, self.sort_and_update_list)
                self.after(0, lambda: self.safe_update_status(f"Đã cập nhật dòng {stt}: {display_name}", "green"))
            else:
                 self.after(0, lambda: self.safe_update_status(f"Không tìm thấy dòng {stt}", "red"))
        except Exception as e:
            self.after(0, lambda: self.safe_update_status("Lỗi cập nhật dòng", "red"))

    # --- API ---
    def fetch_all_videos(self, keyword, page, preload=False):
        # 1. Pexels
        pexels_res = []
        if self.api_key_pexels:
            try:
                headers = {"Authorization": self.api_key_pexels, 'User-Agent': self.get_headers()['User-Agent']}
                orient = {"Ngang": "landscape", "Dọc": "portrait", "Vuông": "square"}.get(self.filter_orientation.get(), "landscape")
                search_query = keyword
                people_choice = self.filter_people.get()
                if people_choice == "Không người": search_query += " no people nobody -people"
                elif people_choice == "1 người": search_query += " one person"
                elif people_choice == "Đám đông": search_query += " crowds people"
                params = {"query": search_query, "per_page": 20, "page": page} 
                if orient: params["orientation"] = orient
                res = requests.get("https://api.pexels.com/videos/search", headers=headers, params=params)
                data = res.json()
                if "videos" in data: 
                    for v in data["videos"]:
                        dur = v['duration']
                        try:
                            mn = int(self.entry_min.get())
                            mx = int(self.entry_max.get())
                            if not (mn <= dur <= mx): continue
                        except: pass
                        pexels_res.append({'id': str(v['id']), 'user': {'name': v['user']['name']}, 'duration': v['duration'], 'image': v['image'], 'video_files': v['video_files'], 'source': 'Pexels'})
            except Exception as e: print(f"Pexels Error: {e}")

        # 2. Pixabay
        pixabay_res = []
        if self.api_key_pixabay:
            try:
                orient_map = {"Ngang": "horizontal", "Dọc": "vertical", "Vuông": "all"}
                orient_pix = orient_map.get(self.filter_orientation.get(), "horizontal")
                search_query_pix = keyword
                if people_choice == "Không người": search_query_pix += " no people"
                params = {'key': self.api_key_pixabay, 'q': search_query_pix, 'page': page, 'per_page': 20, 'video_type': 'film', 'orientation': orient_pix, 'safesearch': 'true'}
                res = requests.get("https://pixabay.com/api/videos/", params=params)
                data = res.json()
                if "hits" in data:
                    for v in data["hits"]:
                        dur = v['duration']
                        try:
                            mn = int(self.entry_min.get())
                            mx = int(self.entry_max.get())
                            if not (mn <= dur <= mx): continue
                        except: pass
                        video_files = []
                        if 'large' in v['videos']: video_files.append({'width': v['videos']['large']['width'], 'link': v['videos']['large']['url']})
                        if 'medium' in v['videos']: video_files.append({'width': v['videos']['medium']['width'], 'link': v['videos']['medium']['url']})
                        
                        # --- FIX THUMBNAIL PIXABAY (V66 - WITH HEADERS) ---
                        thumb_url = ""
                        if 'picture_id' in v:
                             thumb_url = f"https://i.vimeocdn.com/video/{v['picture_id']}_640x360.jpg"
                        
                        pixabay_res.append({'id': f"pix_{v['id']}", 'user': {'name': v['user']}, 'duration': v['duration'], 'image': thumb_url, 'video_files': video_files, 'source': 'Pixabay'})
            except Exception as e: print(f"Pixabay Error: {e}")

        combined = []
        for pex, pix in zip_longest(pexels_res, pixabay_res):
            if pex and str(pex['id']) not in self.global_deleted_ids: combined.append(pex)
            if pix and str(pix['id']) not in self.global_deleted_ids: combined.append(pix)
        return combined

    def select_animal(self, keyword, stt):
        self.current_keyword = keyword; self.selected_keyword = keyword; self.current_stt = stt
        self.update_list_ui()
        display_name = next((i['display'] for i in self.raw_items if i['name'] == keyword), keyword)
        self.lbl_col2_title.configure(text=f"2. Kết Quả: {display_name} (STT: {stt})")
        self.safe_update_status(f"Đang tìm '{keyword}'...", "orange")
        threading.Thread(target=self.run_search, args=(keyword, 1), daemon=True).start()
    def refresh_search(self):
        if self.current_keyword: self.select_animal(self.current_keyword, self.current_stt)
    def load_more(self):
        self.current_page += 1
        self.safe_update_status(f"Tải trang {self.current_page}...", "orange")
        if hasattr(self, 'btn_load_more'): self.btn_load_more.destroy()
        threading.Thread(target=self.run_search, args=(self.current_keyword, self.current_page, True), daemon=True).start()
    def run_search(self, keyword, page, is_append=False):
        videos = self.fetch_all_videos(keyword, page)
        self.after(0, lambda: self.display_results(videos, is_append))

    def display_results(self, videos, is_append=False, is_reload=False):
        if not is_reload: 
            if is_append: self.current_api_results.extend(videos)
            else: self.current_api_results = videos
        
        sort_mode = self.filter_sort.get()
        if sort_mode == "Mới nhất": 
            def get_sort_key(item):
                sid = str(item['id'])
                if sid.startswith('pix_'): return int(sid.replace('pix_',''))
                return int(sid)
            self.current_api_results.sort(key=get_sort_key, reverse=True)

        saved = [v for v in self.current_api_results if str(v['id']) in self.global_saved_ids]
        unsaved = [v for v in self.current_api_results if str(v['id']) not in self.global_saved_ids]
        if self.var_hide_saved.get(): final_list = unsaved
        else: final_list = unsaved + saved 

        if not is_append:
            for w in self.scroll_videos.winfo_children(): w.destroy(); self.current_result_rows = [] 
            self.scroll_videos._parent_canvas.yview_moveto(0.0); self.scroll_videos._parent_canvas.xview_moveto(0.0)

        if not final_list: ctk.CTkLabel(self.scroll_videos, text="Không tìm thấy video.").pack(pady=20); return
        for vid in final_list: self.create_video_row(vid)
        self.btn_load_more = ctk.CTkButton(self.scroll_videos, text="⬇️ TẢI THÊM", fg_color="gray30", command=self.load_more)
        self.btn_load_more.pack(fill="x", pady=10, padx=20)

    def create_video_row(self, vid):
        is_saved = str(vid['id']) in self.global_saved_ids
        frame_color = "gray20" if is_saved else "transparent"
        row = ctk.CTkFrame(self.scroll_videos, fg_color=frame_color)
        row.pack(fill="x", pady=2)
        self.id_to_widget_map[str(vid['id'])] = row
        if not hasattr(self, 'current_result_rows'): self.current_result_rows = []
        self.current_result_rows.append(row)
        
        source_tag = f"[{vid.get('source', 'Pexels')}]"
        info_text = f"  {source_tag} {vid['user']['name']}\n  ID: {vid['id']}"
        btn_info = ctk.CTkButton(row, text=info_text, image=PLACEHOLDER_IMG, compound="left", anchor="w", height=90, fg_color="transparent", border_width=0, text_color=("gray10", "gray90"), font=FONT_NORMAL, command=lambda v=vid, r=row: self.preview_video(v, r))
        btn_info.pack(side="left", fill="x", expand=True)
        right_frame = ctk.CTkFrame(row, fg_color="transparent", width=180); right_frame.pack(side="right", padx=5)
        lbl_duration = ctk.CTkLabel(right_frame, text=f"{vid['duration']}s", font=("Arial", 14, "bold"), text_color="black", width=50); lbl_duration.pack(side="left", padx=5)
        save_state = "disabled" if is_saved else "normal"; save_text = "Đã Lưu" if is_saved else "💾"; save_color = "gray" if is_saved else "green"
        ctk.CTkButton(right_frame, text=save_text, state=save_state, width=60, height=40, font=FONT_BOLD, fg_color=save_color, command=lambda v=vid, r=row: self.fast_save(v, r)).pack(side="left", padx=2)
        ctk.CTkButton(right_frame, text="🗑️", width=40, height=40, font=FONT_BOLD, fg_color="darkred", command=lambda v=vid, r=row: self.fast_delete(v, r)).pack(side="left", padx=2)
        
        if vid['image']:
            # Pass video_url to loader for fallback
            video_url_for_thumb = ""
            if vid['video_files']:
                small_files = [f for f in vid['video_files'] if f['width'] < 1000]
                video_url_for_thumb = small_files[0]['link'] if small_files else vid['video_files'][0]['link']
                
            self.thumb_executor.submit(self.load_thumb, vid['image'], btn_info, video_url_for_thumb)

    def load_thumb(self, img_url, btn, video_url=None):
        # 1. Try Image URL (WITH HEADERS FOR PIXABAY)
        success = False
        if img_url:
            try:
                headers = self.get_headers()
                res = requests.get(img_url, headers=headers, timeout=5)
                if res.status_code == 200:
                    img = Image.open(BytesIO(res.content))
                    ctk_img = ctk.CTkImage(img, size=THUMB_SIZE)
                    self.after(0, lambda: btn.configure(image=ctk_img))
                    success = True
            except: pass
        
        # 2. Fallback FFmpeg
        if not success and video_url:
            try:
                ffmpeg_exe = imageio_ffmpeg.get_ffmpeg_exe()
                # Extract 1 frame at 00:00:01
                cmd = [
                    ffmpeg_exe, '-y', 
                    '-headers', f'User-Agent: {self.get_headers()["User-Agent"]}',
                    '-i', video_url, 
                    '-ss', '00:00:01', 
                    '-vframes', '1', 
                    '-vf', f'scale={THUMB_SIZE[0]}:{THUMB_SIZE[1]}', 
                    '-f', 'image2', 
                    '-c:v', 'mjpeg',
                    'pipe:1'
                ]
                startupinfo = None
                if os.name == 'nt':
                    startupinfo = subprocess.STARTUPINFO()
                    startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                
                process = subprocess.run(cmd, input=None, stdout=subprocess.PIPE, stderr=subprocess.PIPE, startupinfo=startupinfo)
                
                if process.stdout:
                    img = Image.open(BytesIO(process.stdout))
                    ctk_img = ctk.CTkImage(img, size=THUMB_SIZE)
                    self.after(0, lambda: btn.configure(image=ctk_img))
            except Exception as e: 
                print(f"Thumb extract error: {e}")

    def create_placeholder_image(self):
        global PLACEHOLDER_IMG
        img = Image.new('RGB', THUMB_SIZE, color='gray')
        PLACEHOLDER_IMG = ctk.CTkImage(img, size=THUMB_SIZE)
    def start_preload(self, n):
        pending = [item['name'] for item in self.raw_items if item['name'] not in self.session_saved_keywords]
        threading.Thread(target=self.preload_w, args=(pending[:n],), daemon=True).start()
    def preload_w(self, targs):
        for a in targs:
            if a not in self.video_cache:
                self.fetch_api(a, preload=True)
                if a in self.list_widgets: self.after(0, lambda x=a: self.list_widgets[x]['btn'].configure(fg_color="gray30"))
            time.sleep(0.2)
    def stop(self): self.player.stop()
    def seek(self, ms): 
        if self.player.is_playing() or self.player.get_time() > 0:
            current = self.player.get_time(); self.player.set_time(max(0, current + ms))

if __name__ == "__main__":
    app = PexelsFinalV70()
    app.mainloop()
