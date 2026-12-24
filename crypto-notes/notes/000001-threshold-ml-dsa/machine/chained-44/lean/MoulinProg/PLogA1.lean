import MoulinProg.PRelVal
/-! The packed batch: a log that is written place by place. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL
variable (O : Oracle)

theorem w8_one {a : Vec} {o n t : Nat} {f : Nat → FP} (h : W8 a o n f) (ht : t < n) : W8 a (o + 8 * t) 1 fun _ => f t :=
  ⟨by have := h.1; omega, fun i hi => by rw [show i = 0 by omega]; exact h.2 t ht⟩
theorem w8_all {a : Vec} {o n : Nat} {f : Nat → FP} (hs : o + 8 * n ≤ a.size) (h : ∀ t, t < n → W8 a (o + 8 * t) 1 fun _ => f t) : W8 a o n f :=
  ⟨hs, fun i hi => (h i hi).2 0 (by omega)⟩
theorem get_spec {s : Vec} {o' N : Nat} {f : Nat → FP} (h : W8 s o' N f) (bs : Bnd s 256) (hs : s.size < 2 ^ 40) (o n : Nat) (ho : o = o')
    (hn : n < N) : j_pw.Does O [o, n] [s] fun r _ => r = (f n).val := by
  subst ho
  exact (j_pw.spec O s o n bs (by have := h.1; omega) hs).mono fun r _ h' => h'.1.trans (h.2 n hn)
theorem log_lay (T : Task) (e : Nat) : e + 8 * (nS T + 8) ≤ xX T e ∧ xY T e = xX T e + 8 * xb T 12 ∧ xL T e = xY T e + 8 * xb T 12 ∧
    xM T e = xL T e + 8 * lb T 12 ∧ xX' T e = xM T e + 8 * T.b ∧ xX' T e ≤ top T e ∧ xB T e = e + 8 * (nS T + 8) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [xX, xH, xZ, xQ, xB]; omega
  · simp only [top, xC, xD, xN, xU, xY']; omega

/-- The places SX, SY and SL of the log are written, and sx is s outside the log. -/
structure LG (T : Task) (e : Nat) (L : Packed.Layout FP EP Place T) (a : Nat → FP) (s : Vec) (SX SY SL : Nat → Prop) (sx : Vec) : Prop where
  room : Room T e s
  a0 : W8 s e (nS T + 8) a
  but : But (Ico (xX T e) (xM T e)) s sx
  x : ∀ t, SX t → t < xb T 12 ∧ W8 sx (xX T e + 8 * t) 1 fun _ => fX T L a t
  y : ∀ t, SY t → t < xb T 12 ∧ W8 sx (xY T e + 8 * t) 1 fun _ => fY T L a t
  l : ∀ t, SL t → t < lb T 12 ∧ W8 sx (xL T e + 8 * t) 1 fun _ => fL T L a t
section
variable {T : Task} {e : Nat} {L : Packed.Layout FP EP Place T} {a : Nat → FP} {s sx sx' : Vec} {SX SY SL : Nat → Prop}
theorem LG.rm (h : LG T e L a s SX SY SL sx) : Room T e sx :=
  ⟨h.but.bnd, by rw [h.but.size]; exact h.room.small, by rw [h.but.size]; exact h.room.top⟩
theorem LG.av (h : LG T e L a s SX SY SL sx) : W8 sx e (nS T + 8) a :=
  wd_but h.a0 h.but fun x _ h2 c => by have := log_lay T e; have := c.1; omega
theorem LG.mono {SX' SY' SL' : Nat → Prop} (h : LG T e L a s SX SY SL sx) (h1 : ∀ t, SX' t → SX t) (h2 : ∀ t, SY' t → SY t)
    (h3 : ∀ t, SL' t → SL t) : LG T e L a s SX' SY' SL' sx :=
  ⟨h.room, h.a0, h.but, fun t c => h.x t (h1 t c), fun t c => h.y t (h2 t c), fun t c => h.l t (h3 t c)⟩
theorem LG.start {x l : Nat} (hr : Room T e s) (ha : W8 s e (nS T + 8) a) (hx : x ≤ xb T 12) (hl : l ≤ lb T 12) (h : Logged T e L a x l s) :
    LG T e L a s (· < x) (· < x) (· < l) s :=
  ⟨hr, ha, but_refl hr.bnd, fun _ c => ⟨by omega, w8_one h.x' c⟩, fun _ c => ⟨by omega, w8_one h.y' c⟩, fun _ c => ⟨by omega, w8_one h.l' c⟩⟩
theorem LG.done {x l : Nat} (h : LG T e L a s SX SY SL sx) (hx : x ≤ xb T 12) (hl : l ≤ lb T 12) (h1 : ∀ t, t < x → SX t ∧ SY t)
    (h3 : ∀ t, t < l → SL t) : Logged T e L a x l sx := by
  have := log_lay T e; have := h.rm.top
  exact ⟨w8_all (by omega) fun t c => (h.x t (h1 t c).1).2, w8_all (by omega) fun t c => (h.y t (h1 t c).2).2,
    w8_all (by omega) fun t c => (h.l t (h3 t c)).2⟩
theorem keep1 {o o' n t u : Nat} {v : FP} (h : W8 sx (o + 8 * t) 1 fun _ => v) (hb : But (Ico (o' + 8 * u) (o' + 8 * u + 8 * n)) sx sx')
    (c : o + 8 * t + 8 ≤ o' + 8 * u ∨ o' + 8 * u + 8 * n ≤ o + 8 * t) : W8 sx' (o + 8 * t) 1 fun _ => v :=
  wd_but h hb fun x h1 h2 k => by have := k.1; have := k.2; omega
theorem new1 {o n t u : Nat} {f : Nat → FP} (h : W8 sx' (o + 8 * u) n fun j => f (u + j)) (h1 : u ≤ t) (h2 : t < u + n) :
    W8 sx' (o + 8 * t) 1 fun _ => f t := by
  have := w8_one h (show t - u < n by omega)
  rwa [show u + (t - u) = t by omega, show o + 8 * u + 8 * (t - u) = o + 8 * t by omega] at this
theorem LG.putX {u n : Nat} (h : LG T e L a s SX SY SL sx) (hu : u + n ≤ xb T 12) (hb : But (Ico (xX T e + 8 * u) (xX T e + 8 * u + 8 * n)) sx sx')
    (hw : W8 sx' (xX T e + 8 * u) n fun j => fX T L a (u + j)) : LG T e L a s (fun t => SX t ∨ (u ≤ t ∧ t < u + n)) SY SL sx' := by
  have := log_lay T e
  refine ⟨h.room, h.a0, but_trans h.but hb fun x c => by simp only [Ico] at *; omega, fun t c => ?_,
    fun t c => ⟨(h.y t c).1, keep1 (h.y t c).2 hb (by omega)⟩, fun t c => ⟨(h.l t c).1, keep1 (h.l t c).2 hb (by omega)⟩⟩
  by_cases k : u ≤ t ∧ t < u + n
  · exact ⟨by omega, new1 hw k.1 k.2⟩
  · exact ⟨(h.x t (c.resolve_right k)).1, keep1 (h.x t (c.resolve_right k)).2 hb (by omega)⟩
theorem LG.putY {u n : Nat} (h : LG T e L a s SX SY SL sx) (hu : u + n ≤ xb T 12) (hb : But (Ico (xY T e + 8 * u) (xY T e + 8 * u + 8 * n)) sx sx')
    (hw : W8 sx' (xY T e + 8 * u) n fun j => fY T L a (u + j)) : LG T e L a s SX (fun t => SY t ∨ (u ≤ t ∧ t < u + n)) SL sx' := by
  have := log_lay T e
  refine ⟨h.room, h.a0, but_trans h.but hb fun x c => by simp only [Ico] at *; omega,
    fun t c => ⟨(h.x t c).1, keep1 (h.x t c).2 hb (by have := (h.x t c).1; omega)⟩, fun t c => ?_,
    fun t c => ⟨(h.l t c).1, keep1 (h.l t c).2 hb (by omega)⟩⟩
  by_cases k : u ≤ t ∧ t < u + n
  · exact ⟨by omega, new1 hw k.1 k.2⟩
  · exact ⟨(h.y t (c.resolve_right k)).1, keep1 (h.y t (c.resolve_right k)).2 hb (by omega)⟩
theorem LG.putL {u n : Nat} (h : LG T e L a s SX SY SL sx) (hu : u + n ≤ lb T 12) (hb : But (Ico (xL T e + 8 * u) (xL T e + 8 * u + 8 * n)) sx sx')
    (hw : W8 sx' (xL T e + 8 * u) n fun j => fL T L a (u + j)) : LG T e L a s SX SY (fun t => SL t ∨ (u ≤ t ∧ t < u + n)) sx' := by
  have := log_lay T e
  refine ⟨h.room, h.a0, but_trans h.but hb fun x c => by simp only [Ico] at *; omega,
    fun t c => ⟨(h.x t c).1, keep1 (h.x t c).2 hb (by have := (h.x t c).1; omega)⟩,
    fun t c => ⟨(h.y t c).1, keep1 (h.y t c).2 hb (by have := (h.y t c).1; omega)⟩, fun t c => ?_⟩
  by_cases k : u ≤ t ∧ t < u + n
  · exact ⟨by omega, new1 hw k.1 k.2⟩
  · exact ⟨(h.l t (c.resolve_right k)).1, keep1 (h.l t (c.resolve_right k)).2 hb (by omega)⟩
/-- The log seen from sx itself, and after a write beyond the log. -/
theorem LG.base (h : LG T e L a s SX SY SL sx) : LG T e L a sx SX SY SL sx := ⟨h.rm, h.av, but_refl h.but.bnd, h.x, h.y, h.l⟩
theorem LG.out {o n : Nat} (h : LG T e L a s SX SY SL sx) (ho : xM T e ≤ o) (hb : But (Ico o n) sx sx') : LG T e L a sx' SX SY SL sx' := by
  have := log_lay T e
  have k : ∀ {u m f}, W8 sx u m f → u + 8 * m ≤ o → W8 sx' u m f := fun w c => wd_but w hb fun x _ h2 d => by have := d.1; omega
  exact ⟨⟨hb.bnd, by rw [hb.size]; exact h.rm.small, by rw [hb.size]; exact h.rm.top⟩, k h.av (by omega), but_refl hb.bnd,
    fun t c => ⟨(h.x t c).1, k (h.x t c).2 (by have := (h.x t c).1; omega)⟩, fun t c => ⟨(h.y t c).1, k (h.y t c).2 (by have := (h.y t c).1; omega)⟩,
    fun t c => ⟨(h.l t c).1, k (h.l t c).2 (by have := (h.l t c).1; omega)⟩⟩
theorem put_spec {s : Vec} (bs : Bnd s 256) (hs : s.size < 2 ^ 40) (v : FP) (o n x : Nat) (h : o + 8 * n + 8 ≤ s.size) (hx : x = v.val) :
    j_pput.Does O [o, n, x] [s] fun _ out => But (Ico (o + 8 * n) (o + 8 * n + 8 * 1)) s (out 0) ∧ W8 (out 0) (o + 8 * n) 1 fun _ => v :=
  (j_pput.spec O s o n x bs h hs (by rw [hx]; exact Nat.lt_trans (val_lt v) (by decide))).mono fun _ out h' =>
    ⟨h'.1, by rw [h'.1.size]; omega, fun i hi => by rw [show i = 0 by omega]; exact h'.2.trans hx⟩
theorem one_add {o n : Nat} {f : Nat → FP} (h : W8 sx o 1 fun _ => f n) : W8 sx o 1 fun j => f (n + j) :=
  ⟨h.1, fun i hi => by have := h.2 i hi; obtain rfl : i = 0 := by omega
                       exact this⟩
variable (h : LG T e L a s SX SY SL sx)
include h
theorem getA (o n : Nat) (ho : o = e) (hn : n < nS T + 8) : j_pw.Does O [o, n] [sx] fun r _ => r = (a n).val :=
  get_spec O h.av h.rm.bnd h.rm.small o n ho hn
theorem putX (o n x : Nat) (ho : o = xX T e) (hn : n < xb T 12) (hx : x = (fX T L a n).val) :
    j_pput.Does O [o, n, x] [sx] fun _ out => LG T e L a s (fun t => SX t ∨ t = n) SY SL (out 0) := by
  subst ho; have := log_lay T e; have := h.rm.top
  exact (put_spec O h.rm.bnd h.rm.small _ _ n x (by omega) hx).mono fun _ _ k =>
    (h.putX (n := 1) (by omega) k.1 (one_add k.2)).mono (fun t c => c.imp id fun c => by omega) (fun _ => id) fun _ => id
theorem putY (o n x : Nat) (ho : o = xY T e) (hn : n < xb T 12) (hx : x = (fY T L a n).val) :
    j_pput.Does O [o, n, x] [sx] fun _ out => LG T e L a s SX (fun t => SY t ∨ t = n) SL (out 0) := by
  subst ho; have := log_lay T e; have := h.rm.top
  exact (put_spec O h.rm.bnd h.rm.small _ _ n x (by omega) hx).mono fun _ _ k =>
    (h.putY (n := 1) (by omega) k.1 (one_add k.2)).mono (fun _ => id) (fun t c => c.imp id fun c => by omega) fun _ => id
theorem putL (o n x : Nat) (ho : o = xL T e) (hn : n < lb T 12) (hx : x = (fL T L a n).val) :
    j_pput.Does O [o, n, x] [sx] fun _ out => LG T e L a s SX SY (fun t => SL t ∨ t = n) (out 0) := by
  subst ho; have := log_lay T e; have := h.rm.top
  exact (put_spec O h.rm.bnd h.rm.small _ _ n x (by omega) hx).mono fun _ _ k =>
    (h.putL (n := 1) (by omega) k.1 (one_add k.2)).mono (fun _ => id) (fun _ => id) fun t c => c.imp id fun c => by omega
end

/-- Four times the coefficients of the table. -/
def wI (k : Nat) : Int := [-683, -459, 662, -54, -146, -94, -614, 0, 0, 280, -1528, -102, 394, 1305, -392, 688, -941, 436,
  -2888, -2838, -552, -2030, -1452, -1718, 322, 0, 0, 2198, 3044, -2926, 1730, -1294, -1778, 2698, 184, 1560,
  4, 2].getD k 0
theorem _root_.Threshold.JCode.j_pwtT.size : j_pwtT.data.size = 38 := by decide
theorem _root_.Threshold.JCode.j_pwtT.bnd : Bnd j_pwtT.data 16291530649 := Bnd.of_all (by decide) (by decide +kernel)
theorem two_ne : (2 : FP) ≠ 0 := by decide +kernel
theorem four_ne : (4 : FP) ≠ 0 := by decide +kernel
theorem wt_tab {k : Nat} (hk : k < 38) : (nat (rd j_pwtT.data k) : FP) = 2 ^ 44 * ((wI k : FP) * 4⁻¹) := by
  have h : ∀ k, k < 38 → ((rd j_pwtT.data k : Int) * 4 - 17592186044416 * wI k) % (Fields.P : Nat) = 0 := by decide +kernel
  have z : (((rd j_pwtT.data k : Int) * 4 - 17592186044416 * wI k : Int) : FP) = 0 := val_inj (by rw [val_int, h k hk]; rfl)
  rw [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Ring.intCast_ofNat, Lean.Grind.Ring.intCast_ofNat] at z
  rw [nat_cast]
  have := four_ne
  grind
theorem wI_one : (wI 36 : FP) * 4⁻¹ = 1 ∧ (wI 37 : FP) * 4⁻¹ = 2⁻¹ := by
  have := two_ne; have := four_ne
  rw [show wI 36 = 4 from rfl, show wI 37 = 2 from rfl, Lean.Grind.Ring.intCast_ofNat, Lean.Grind.Ring.intCast_ofNat]
  constructor <;> grind
theorem cancel {x y c w : FP} (h : x * c = y * (c * w)) (hc : c ≠ 0) : x = w * y := by grind
theorem subP (u v : FP) (a b : Nat) (ha : a = u.val) (hb : b = v.val) : j_sub.Does O [a, b, 16291530649] [] fun r _ => r = (u - v).val := by
  subst ha hb
  exact (j_sub.spec O (p := Fields.P) _ _ Md.P (val_lt u) (val_lt v)).mono fun r _ h => by rw [← val_nat h.1, h.2, nat_val, nat_val]
theorem addP (u v : FP) (a b : Nat) (ha : a = u.val) (hb : b = v.val) : j_add.Does O [a, b, 16291530649] [] fun r _ => r = (u + v).val := by
  subst ha hb
  exact (j_add.spec O (p := Fields.P) _ _ Md.P (val_lt u) (val_lt v)).mono fun r _ h => by rw [← val_nat h.1, h.2, nat_val, nat_val]
theorem halves : ((2 : FP)⁻¹).val = 8145765325 ∧ (0 : FP).val = 0 := by
  have b : (nat 8145765325 : FP) * 2 = 1 := by decide +kernel
  have := two_ne
  refine ⟨?_, rfl⟩
  rw [show (2 : FP)⁻¹ = nat 8145765325 by grind]; exact val_nat (by decide)
/-- The sizes that the relations of rounds 4 to 6 use. -/
theorem Dims.log {T : Task} {e me : Nat} {z : Vec} (hz : Dims T e me z) : 5 ≤ T.c ∧ T.c ≤ 128 ∧ T.G ≤ 40 ∧ T.b = 256 * T.c ∧
    T.R = 3328 * T.c + 356 * T.G ∧ T.wd * T.nmx ≤ 76160 ∧ nS T < 2 ^ 22 ∧ PM T = 3 * T.b + 1642 * T.G ∧
    nS T = base T + 2 * T.R + T.b + PM T ∧ base T = T.wd * T.nmx + T.R + PM T + 16 ∧ xb T 12 = 25 * T.b + 4346 * T.G ∧
    lb T 12 = 5 * T.b + 1890 * T.G := by
  have a := hz.le; have b := hz.vals; have c := T.sizes hz.hm
  exact ⟨by omega, by omega, by omega, T.b_eq, rfl, by omega, by omega, rfl, by omega, by omega, rfl, rfl⟩
theorem psg_spec {T : Task} {e me : Nat} {L : Packed.Layout FP EP Place T} {a : Nat → FP} {s sx z : Vec} {SX SL : Nat → Prop}
    (hz : Dims T e me z) (h : LG T e L a s SX SX SL sx) (x n k : Nat) (hx : x < xb T 12) (hn : n < T.R) (hk : k < 38)
    (e1 : fX T L a x = (wI k : FP) * 4⁻¹ * a (isrc T n)) (e2 : fY T L a x = a (iρb T n)) :
    j_psg.Does O [x, n, k] [sx, z] fun _ out => LG T e L a s (fun t => SX t ∨ t = x) (fun t => SX t ∨ t = x) SL (out 0) := by
  have sz := hz.size
  obtain ⟨-, -, -, -, -, -, -, -, -, g9, -, g11, -, -, g14, -, -, -, -, -, -, -, g24, -⟩ := hz.get
  obtain ⟨g35, -, -, -, -, -, -, -, -, -, -, -, g47, g48, -⟩ := hz.places
  obtain ⟨v1, v2, v3, v4, -⟩ := hz.vals
  have p : rd z 9 * rd z 14 = T.wd * T.nmx := by rw [g9, g14]
  have b : nS T < 2 ^ 22 := by have := hz.le; omega
  vc_start
  vc_call (getA O h)
  have bt := j_pwtT.bnd k
  have ba := val_lt (a (rd z 9 * rd z 14 + n))
  vc_step 1
  have m : j_montp_r = (fX T L a x).val := by
    have t := h_j_montp.2
    rw [wt_tab hk, h_j_pw, nat_val, p, ← sc_P] at t
    have n0 : sc Fields.P ≠ 0 := sc_ne Md.P
    rw [e1, isrc, ← cancel t n0, val_nat (p := Fields.P) h_j_montp.1]
  vc_call (putX O h)
  vc_call (getA O h_j_pput)
  vc_call (putY O h_j_pput)
  vc
  exact h_j_pput
  all_goals first | omega | (rw [h_j_pw, e2, g24, g11]; rfl)
/-- The first source of lane r of unit u, and the number of its first signs. -/
def srcU (c u r : Nat) : Nat := c * (104 * (u / 8) + ((if u % 8 < 4 then 12 * (u % 8) + 8 else 14 * (u % 8)) - 8)) + r
def nsg (u : Nat) : Nat := if u % 8 < 4 then 7 else 9
theorem srcU_lt {c u r e : Nat} (hu : u < 256) (hr : r < c) (he : e < nsg u + 5) : srcU c u r + c * e < 3328 * c := by
  have : c * (104 * (u / 8) + ((if u % 8 < 4 then 12 * (u % 8) + 8 else 14 * (u % 8)) - 8) + e) + r < c * 3328 :=
    Index.divmod_lt hr (by unfold nsg at he; split at he <;> simp only [*, if_true, if_false] <;> omega)
  rw [Nat.mul_add c _ e] at this
  unfold srcU; omega
theorem psrc_spec {T : Task} {e me : Nat} {z : Vec} (hz : Dims T e me z) {u r : Nat} (hu : u < 256) (hr : r < T.c) :
    j_psrc.Does O [u, r] [z] fun x _ => x = srcU T.c u r := by
  have sz := hz.size
  have g7 : rd z 7 = T.c := hz.get.2.2.2.2.2.2.2.1
  have c := hz.log.2.1
  have b := srcU_lt (e := 0) hu hr (by omega)
  unfold srcU at b ⊢
  vc_start
  vc
  all_goals first | omega | (rw [g7, ht]) | (split <;> omega) | (rw [g7, ht]; omega)
theorem pnine_spec {T : Task} {eb me : Nat} {L : Packed.Layout FP EP Place T} {av : Nat → FP} {s0 sx z : Vec} {SX SL : Nat → Prop}
    (hz : Dims T eb me z) (h : LG T eb L av s0 SX SX SL sx) (x u r w : Nat) (hx : x + 9 ≤ xb T 12) (hu : u < 256) (hr : r < T.c) (hw : w ≤ 18)
    (F : ∀ k, k < 9 → fX T L av (x + k) = (wI (w + if nsg u = 7 then k else 9 + k) : FP) * 4⁻¹ * av (isrc T (srcU T.c u r + T.c * if k < nsg u then k else 0)) ∧
      fY T L av (x + k) = av (iρb T (srcU T.c u r + T.c * if k < nsg u then k else 0))) :
    j_pnine.Does O [x, u, r, w] [sx, z] fun _ out =>
      LG T eb L av s0 (fun t => SX t ∨ (x ≤ t ∧ t < x + 9)) (fun t => SX t ∨ (x ≤ t ∧ t < x + 9)) SL (out 0) := by
  have sz := hz.size
  have g7 : rd z 7 = T.c := hz.get.2.2.2.2.2.2.2.1
  obtain ⟨c1, c2, c3, c4, c5, -, -, -, -, -, c6, -⟩ := hz.log
  vc_start
  vc_call psrc_spec O hz hu hr
  vc_step 1
  have e1 : n = nsg u := hn
  vc_for LG T eb L av s0 (fun t => SX t ∨ (x ≤ t ∧ t < x + e)) (fun t => SX t ∨ (x ≤ t ∧ t < x + e)) SL sx
  · exact h.mono (fun _ c => c.elim id fun c => by omega) (fun _ c => c.elim id fun c => by omega) fun _ => id
  · have f := F e hi_e
    have l := srcU_lt (c := T.c) (e := if e < nsg u then e else 0) hu hr (by split <;> omega)
    rw [← e1, ← h_j_psrc, ← g7] at f l
    vc_call (psg_spec O hz inv _ _ _ (by omega) (by omega) (by split <;> omega) f.1 f.2)
    vc
    have k : ∀ t, SX t ∨ (x ≤ t ∧ t < x + (e + 1)) → (SX t ∨ (x ≤ t ∧ t < x + e)) ∨ t = x + e := fun t c =>
      c.elim (fun c => .inl (.inl c)) fun c => if k : t = x + e then .inr k else .inl (.inr (by omega))
    exact h_j_psg.mono k k fun _ => id
  · vc
    exact inv
end Threshold.JPf.Pk
