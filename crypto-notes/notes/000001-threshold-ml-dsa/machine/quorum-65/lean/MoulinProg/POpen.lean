import MoulinProg.PRelVal
import MoulinProg.PRelVal1
/-! The packed batch: the values of a round under their masks. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem op_get8 {a : Vec} {o n k m x y : Nat} {f : Nat → FP} (w : W8 a o n f) (h : k + m ≤ n) (hx : x = o + 8 * k) (hy : y = 8 * m) :
    Wd 8 (slice a x y) 0 m fun i => f (k + i) := by
  have e := (Wd.sub (w8_iff.1 w) h).slice (u := x) (l := y) (by omega) (by omega) (by have := w.1; omega)
  rwa [show o + 8 * k - x = 0 by omega] at e
theorem op_tab_add {α : Type} (m l : Nat) (F : Nat → α) : tab (m + l) F = tab m F ++ tab l fun i => F (m + i) := by
  simp [tab, List.range_add, Function.comp_def]
theorem op_len_encP (m : Nat) (F : Nat → FP) : (encP (tab m F)).length = lenP m := by rw [← encZ_P, length_encZ, lenZ_P]; simp [tab]
/-- One more chunk of a packed vector. -/
theorem op_putP {a0 a b : Vec} {t m l o m' : Nat} {F : Nat → FP} (h : But (Ico t (t + lenP m)) a0 a ∧ Has a t (encP (tab m F))) (hm2 : m % 2 = 0)
    (hb : b.toList = encZ (tab l fun i => F (m + i))) (hm : m' = m + l) (hs : t + lenP m' ≤ a0.size) (ho : o = t + lenP m) :
    But (Ico t (t + lenP m')) a0 (splice a o b) ∧ Has (splice a o b) t (encP (tab m' F)) := by
  subst ho hm
  have sa := h.1.size
  have sb : b.size = lenP l := by rw [size_of_toList hb, encZ_P, op_len_encP]
  have ad : lenP (m + l) = lenP m + lenP l := by rw [← lenZ_P, lenZ_add hm2, lenZ_P, lenZ_P]
  have bb : Bnd b 256 := Pf.bnd_of_bytes hb (encZ_bytes _)
  refine ⟨but_trans h.1 (but_splice h.1.bnd bb (by omega)) fun x hx => by unfold Ico at *; omega, ?_⟩
  rw [op_tab_add, ← encZ_P, encZ_append (by simpa [tab] using hm2), encZ_P, Has.append, op_len_encP, ← hb]
  exact ⟨h.2.keep size_splice fun k _ hk => rd_splice_out (by rw [op_len_encP] at hk; omega), Has.splice (by omega)⟩
theorem op_has_nil {a : Vec} {t : Nat} (h : t ≤ a.size) (F : Nat → FP) : Has a t (encP (tab 0 F)) := ⟨h, rfl⟩
theorem op_val_of {r : Nat} {v : FP} (h : r < Fields.P ∧ (nat r : FP) = v) : r = v.val := by rw [← h.2]; exact (val_nat h.1).symm
section
variable {a b : Nat} {x y : FP}
theorem op_addV (ha : a = x.val) (hb : b = y.val) : j_add.Does O [a, b, Fields.P] [] fun r _ => r = (x + y).val :=
  (j_add.spec O a b Md.P (ha ▸ val_lt x) (hb ▸ val_lt y)).mono fun _ _ h => op_val_of (by rwa [ha, hb, nat_val, nat_val] at h)
theorem op_subV (ha : a = x.val) (hb : b = y.val) : j_sub.Does O [a, b, Fields.P] [] fun r _ => r = (x - y).val :=
  (j_sub.spec O a b Md.P (ha ▸ val_lt x) (hb ▸ val_lt y)).mono fun _ _ h => op_val_of (by rwa [ha, hb, nat_val, nat_val] at h)
theorem op_mulV (ha : a = x.val) (hb : b = y.val) : j_mul.Does O [a, b, Fields.P] [] fun r _ => r = (x * y).val :=
  (j_mul.spec O a b Md.P (ha ▸ val_lt x) (hb ▸ val_lt y)).mono fun _ _ h => op_val_of (by rwa [ha, hb, nat_val, nat_val] at h)
theorem op_upV (ha : a = ((sc Fields.P)⁻¹ * x).val) : j_up.Does O [a, Fields.P] [] fun r _ => r = x.val :=
  (j_up.spec O a Md.P (ha ▸ val_lt _)).mono fun _ _ h => op_val_of (by
    have := sc_ne Md.P
    rw [ha, nat_val] at h; exact ⟨h.1, h.2.trans (by grind)⟩)
end
theorem op_pwV {s : Vec} {o n k : Nat} {f : Nat → FP} (h : W8 s o n f) (hk : k < n) (bs : Bnd s 256) (hs : s.size < 2 ^ 40) :
    j_pw.Does O [o, k] [s] fun r _ => r = (f k).val :=
  (j_pw.spec O s o k bs (by have := h.1; omega) hs).mono fun _ _ e => e.1.trans (h.2 k hk)
theorem op_dotV {x y y0 : Vec} {w : Nat} {f g : Nat → FP} (hx : IsV x w f) (hy : IsV y w g) (s0 : y0.size = 64) (b0 : Bnd y0 Fields.P) (hw : w ≤ 64) :
    j_dot1.Does O [0, 1, Fields.P] [x, splice y0 0 y] fun r _ => r = ((sc Fields.P)⁻¹ * lsum (List.range w) fun k => f k * g k).val := by
  have ne := sc_ne Md.P
  refine (dot1_spec O Md.P (u := fun k => (sc Fields.P)⁻¹ * f k) (hx.congr fun k _ => by grind)
    (IsV.of_bnd (n := 64) (by rw [size_splice, s0]) (b0.splice hy.bnd)) (by omega) (by omega) (by omega)).mono fun _ _ h => ?_
  rw [h, ← lsum_mul_left]
  refine congrArg _ (lsum_congr fun k hk => ?_)
  have hk := List.mem_range.1 hk
  have sy := hy.size
  rw [rd_splice_in (by omega) (by omega) (by omega), show 0 + 1 * k - 0 = k by omega, hy.get hk, nat_val]; grind
theorem op_pre_succ (T : Task) (n j : Nat) : pre T n (j + 1) = pre T n j + np T n j := sum_range_succ _ _
theorem op_pre_mono (T : Task) (n : Nat) {j k : Nat} (h : j ≤ k) : pre T n j ≤ pre T n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [op_pre_succ]; omega
theorem op_lay (T : Task) (e : Nat) : xZ T e + 8 * (T.wd * nD T) ≤ top T e ∧ xX T e + 8 * xb T 12 ≤ top T e ∧ xY T e + 8 * xb T 12 ≤ top T e ∧
    xL T e + 8 * lb T 12 ≤ top T e ∧ e + 8 * (nS T + 12) ≤ top T e := by
  simp only [top, xC, xD, xN, xU, xY', xX', xM, xL, xY, xX, xH, xZ, xQ, xB]; omega
theorem op_to12 (T : Task) {n : Nat} (h : n ≤ 12) : xb T n ≤ xb T 12 ∧ lb T n ≤ lb T 12 := by
  unfold xb lb; split <;> simp <;> omega
theorem popen_core {T : Task} {e me n o : Nat} {z sx lv : Vec} {live : Nat → Nat} {fx fy fl zf F : Nat → FP} (hz : Dims T e me z) (hr : Room T e sx)
    (h4 : 4 ≤ n) (h11 : n ≤ 11) (hl : T.Live live) (hv : lv.size = 32) (he : ∀ t, t < T.K → rd lv t = live t)
    (hX : W8 sx (rd z 47) (xb T (n + 1)) fx) (hY : W8 sx (rd z 48) (xb T (n + 1)) fy) (hL : W8 sx (rd z 40) (lb T (n + 1)) fl)
    (hm : W8 sx (rd z 38) (T.wd * nD T) zf) (ho : top T e ≤ o) (hs : o + lenP (T.cnt n) ≤ sx.size)
    (hF : ∀ j, j < T.cnt n → F j = lsum (List.range (np T n j)) (fun k => fx (xb T n + pre T n j + k) * fy (xb T n + pre T n j + k)) +
      fl (lb T n + j) - zf (T.maskNo live n j)) :
    j_popen.Does O [n, o] [sx, z, lv] fun _ out => But (Ico o (o + lenP (T.cnt n))) sx (out 0) ∧ Has (out 0) o (encP (tab (T.cnt n) F)) := by
  obtain ⟨-, -, -, z38, -, z40, -, -, -, -, -, -, z47, z48, -⟩ := hz.places
  have z11 := hz.get.2.2.2.2.2.2.2.2.2.2.2.1
  have zs := hz.size
  have zb := hz.bnd
  have ly := op_lay T e
  have t12 := op_to12 T (n := n + 1) (by omega)
  have su := succ_eq T h4 h11
  have bs := hr.bnd
  have ss := hr.small
  vc_start
  vc_call pcnt_spec O hz (by omega) h11
  obtain ⟨rfl, c21⟩ := h_j_pcnt
  vc_call plb_spec O hz (by omega)
  obtain ⟨rfl, l21⟩ := h_j_plb
  vc_call pmb_spec O hz h4 h11
  have pm : PM T < 2 ^ 22 := by have := hz.vals; have := hz.le; omega
  vc_step 1
  obtain rfl : st = T.st n := by omega
  vc_call pxb_spec O hz h11
  obtain ⟨rfl, x21⟩ := h_j_pxb
  vc_for (But (Ico o (o + lenP (min (T.cnt n) (512 * b)))) sx₀ sx ∧ Has sx o (encP (tab (min (T.cnt n) (512 * b)) F))) ∧
    c = xb T n + pre T n (min (T.cnt n) (512 * b)) ∧ Bnd a Fields.P ∧ Bnd x Fields.P ∧ Bnd y Fields.P
  · rw [Nat.mul_zero, Nat.min_zero]
    exact ⟨⟨but_refl bs, op_has_nil (a := sx) (t := o) (by omega) F⟩, rfl, Bnd.zeros (by decide), Bnd.zeros (by decide), Bnd.zeros (by decide)⟩
  · have e0 : min (T.cnt n) (512 * b) = 512 * b := by omega
    rw [e0] at inv
    obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    have b0 := i1.1.bnd
    have kp : ∀ {u k : Nat} {f : Nat → FP}, W8 _ u k f → u + 8 * k ≤ o → W8 sx u k f := fun h hk =>
      wd_but (w8_iff.1 h) i1.1 fun y _ _ hy => by unfold Ico at hy; omega
    have wX := kp hX (by omega)
    have wY := kp hY (by omega)
    have wL := kp hL (by omega)
    have wZ := kp hm (by omega)
    vc_step 1
    have m1 : m ≤ 512 ∧ 512 * b + m ≤ T.cnt n ∧ min (T.cnt n) (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
    vc_for c = xb T n + pre T n (512 * b + t) ∧ Bnd a Fields.P ∧ Bnd x Fields.P ∧ Bnd y Fields.P ∧ ∀ k, k < t → rd a k = (F (512 * b + k)).val
    · exact ⟨i2, i3, i4, i5, nofun⟩
    · obtain ⟨j1, j2, j3, j4, j5⟩ := inv
      vc_step 1
      have jl : j < T.cnt n := by omega
      have pj := op_pre_mono T n (show j + 1 ≤ T.cnt n from jl)
      rw [op_pre_succ] at pj
      rw [← hj] at j1
      vc_call pnp_spec O hz (n := n) (j := j) (by omega)
      obtain ⟨rfl, w15⟩ := h_j_pnp
      have gX := op_get8 wX (k := c) (m := np T n j) (by omega) rfl rfl
      have gY := op_get8 wY (k := c) (m := np T n j) (by omega) rfl rfl
      have sX := wX.1
      have sY := wY.1
      vc_call fun u h1 => ld_spec O Md.P (a := u) h1 gX b0.slice (by omega)
      have lx := h_j_ld
      vc_call fun u h1 => ld_spec O Md.P (a := u) h1 gY b0.slice (by omega)
      vc_call op_dotV O lx h_j_ld sz_y j4 w15
      vc_call op_upV O h_j_dot1
      vc_call op_pwV O wL (k := lb T n + j) (by omega) b0 (by omega)
      vc_call op_addV O h_j_up h_j_pw
      vc_call pmaskno_spec O hz hl hv he h4 jl
      obtain ⟨rfl, mk⟩ := h_j_pmaskno
      vc_call op_pwV O wZ mk b0 (by omega)
      vc_call op_subV O h_j_add h_j_pw
      have v1 := h_j_sub ▸ val_lt (p := Fields.P) _
      vc
      refine ⟨by rw [show 512 * b + (t + 1) = j + 1 by omega, op_pre_succ]; omega, j2.wr v1, j3.splice lx.bnd, j4.splice h_j_ld.bnd, fun k hk => ?_⟩
      rw [rd_wr]
      split
      · rename_i c1
        rw [c1.1, ← hj, hF j jl, h_j_sub, j1]
      · exact j5 k (by omega)
    · obtain ⟨j1, j2, j3, j4, j5⟩ := inv
      have l1 : lenP (512 * b) = 2304 * b := by unfold lenP; omega
      have l2 : lenP (512 * b + m) = 2304 * b + lenP m := by unfold lenP; omega
      have l3 : lenP (512 * b + m) ≤ lenP (T.cnt n) := by unfold lenP; omega
      have ia : IsV (slice a 0 m) m fun i => F (512 * b + i) := ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact j5 k hk⟩
      vc_step 1
      have e1 := h_j_bytes.1.trans (lenZ_P m)
      vc_call fun u h1 => pack_spec O Md.P (s := u) ia h1 (by omega)
      · vc
        rw [m1.2.2]
        exact ⟨op_putP i1 (by omega) h_j_pack rfl (by omega) (by omega), j1, j2, j3, j4⟩
      · rw [size_slice (by omega)]; exact h_j_bytes.1
  · vc
    have := inv.1
    rwa [show min (T.cnt n) (512 * ((T.cnt n + 511) / 2 ^ 9)) = T.cnt n by omega] at this
theorem psq_core {T : Task} {e me o : Nat} {z sx : Vec} {f zf F : Nat → FP} (hz : Dims T e me z) (hr : Room T e sx)
    (hA : W8 sx e (nS T + 12) f) (hm : W8 sx (xZ T e) (T.wd * nD T) zf) (ho : top T e ≤ o) (hs : o + lenP T.R ≤ sx.size)
    (hb : T.wd * (T.nmx + T.nun) + T.R ≤ T.wd * nD T)
    (hF : ∀ j, F j = f (T.wd * T.nmx + j) * f (T.wd * T.nmx + j) - zf (T.wd * (T.nmx + T.nun) + j)) :
    j_psq.Does O [o] [sx, z] fun _ out => But (Ico o (o + lenP T.R)) sx (out 0) ∧ Has (out 0) o (encP (tab T.R F)) := by
  obtain ⟨z35, -, -, z38, -⟩ := hz.places
  obtain ⟨-, -, -, -, -, -, -, -, -, z9, -, z11, -, -, z14, z15, -⟩ := hz.get
  have zs := hz.size
  have ly := op_lay T e
  have va := hz.vals
  have bs := hr.bnd
  have ss := hr.small
  have le := hz.le
  have p1 : rd z 9 * rd z 14 = T.wd * T.nmx := by rw [z9, z14]
  have p2 : rd z 9 * (rd z 14 + rd z 15) = T.wd * (T.nmx + T.nun) := by rw [z9, z14, z15]
  have q1 : rd z 9 < 2 ^ 7 := by omega
  have q2 : rd z 14 < 2 ^ 21 ∧ rd z 15 < 2 ^ 21 := by unfold nV at le; omega
  have q3 := q2.1
  have q4 := q2.2
  have q5 : rd z 11 < 2 ^ 22 := by omega
  have q6 : rd z 35 < 2 ^ 41 := hz.bnd _
  have q7 : rd z 38 < 2 ^ 41 := hz.bnd _
  vc_start
  vc_for (But (Ico o (o + lenP (min T.R (512 * b)))) sx₀ sx ∧ Has sx o (encP (tab (min T.R (512 * b)) F))) ∧ Bnd a Fields.P ∧ Bnd y Fields.P
  · rw [Nat.mul_zero, Nat.min_zero]
    exact ⟨⟨but_refl bs, op_has_nil (a := sx) (t := o) (by omega) F⟩, Bnd.zeros (by decide), Bnd.zeros (by decide)⟩
  · have e0 : min T.R (512 * b) = 512 * b := by omega
    rw [e0] at inv
    obtain ⟨i1, i3, i5⟩ := inv
    have b0 := i1.1.bnd
    have kp : ∀ {u k : Nat} {f : Nat → FP}, W8 _ u k f → u + 8 * k ≤ o → W8 sx u k f := fun h hk =>
      wd_but (w8_iff.1 h) i1.1 fun y _ _ hy => by unfold Ico at hy; omega
    have wA := kp hA (by omega)
    have wZ := kp hm (by omega)
    have sA := wA.1
    have sZ := wZ.1
    vc_step 1
    have m1 : m ≤ 512 ∧ 512 * b + m ≤ T.R ∧ min T.R (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
    have gA := op_get8 wA (k := T.wd * T.nmx + 512 * b) (m := m) (x := e + 8 * (rd z 9 * rd z 14 + 512 * b)) (by omega) (by omega) rfl
    have gZ := op_get8 wZ (k := T.wd * (T.nmx + T.nun) + 512 * b) (m := m) (x := rd z 38 + 8 * (rd z 9 * (rd z 14 + rd z 15) + 512 * b))
      (by omega) (by omega) rfl
    vc_call fun u h1 => ld_spec O Md.P (a := u) h1 gA b0.slice (by omega)
    have la := h_j_ld
    vc_call fun u h1 => ld_spec O Md.P (a := u) h1 gZ b0.slice (by omega)
    have by' := i5.splice (o := 0) h_j_ld.bnd
    have ry : ∀ k, k < m → rd (splice y 0 y') k = (zf (T.wd * (T.nmx + T.nun) + 512 * b + k)).val := fun k hk => by
      rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero]; exact h_j_ld.get hk
    generalize hy : splice y 0 y' = w at by' ry ⊢
    have sw : w.size = 512 := by rw [← hy, size_splice]; omega
    vc_for Bnd a Fields.P ∧ (∀ k, k < t → rd a k = (F (512 * b + k)).val) ∧
      ∀ k, t ≤ k → k < m → rd a k = (f (T.wd * T.nmx + 512 * b + k)).val
    · exact ⟨i3.splice la.bnd, nofun, fun k _ hk => by rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero]; exact la.get hk⟩
    · obtain ⟨j2, j5, j6⟩ := inv
      vc_call op_mulV O (j6 t (Nat.le_refl _) hi_t) (j6 t (Nat.le_refl _) hi_t)
      vc_call op_subV O h_j_mul (ry t hi_t)
      have v1 := h_j_sub ▸ val_lt (p := Fields.P) _
      vc
      refine ⟨j2.wr v1, fun k hk => ?_, fun k h1 h2 => by rw [rd_wr_ne (by omega)]; exact j6 k (by omega) h2⟩
      rw [rd_wr]
      split
      · rename_i c1
        rw [c1.1, hF, h_j_sub, Nat.add_assoc, Nat.add_assoc]
      · exact j5 k (by omega)
    · obtain ⟨j2, j5, -⟩ := inv
      have l1 : lenP (512 * b) = 2304 * b := by unfold lenP; omega
      have l2 : lenP (512 * b + m) = 2304 * b + lenP m := by unfold lenP; omega
      have l3 : lenP (512 * b + m) ≤ lenP T.R := by unfold lenP; omega
      have ia : IsV (slice a 0 m) m fun i => F (512 * b + i) := ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact j5 k hk⟩
      vc_step 1
      have e1 := h_j_bytes.1.trans (lenZ_P m)
      vc_call fun u h1 => pack_spec O Md.P (s := u) ia h1 (by omega)
      · vc
        rw [m1.2.2]
        exact ⟨op_putP i1 (by omega) h_j_pack rfl (by omega) (by omega), j2, by'⟩
      · rw [size_slice (by omega)]; exact h_j_bytes.1
  · vc
    have := inv.1
    rwa [show min T.R (512 * ((rd z 11 + 511) / 2 ^ 9)) = T.R by omega] at this

variable {R : Par} (hp : R.pk) (hR : R.Ok) {e me : Nat} {z sx : Vec} (hz : Dims R.task e me z) (hr : Room R.task e sx) {cs : List Common}
  {a : Nat → FP} (ha : W8 sx e (nS R.task + 12) a)
include hp hR hz hr ha

variable {zf : Nat → FP} (hm : W8 sx (xZ R.task e) (R.task.wd * nD R.task) zf) {o : Nat} (ho : top R.task e ≤ o)
include hm ho
theorem popen_spec {n : Nat} {lv : Vec} {live : Nat → Nat} (h4 : 4 ≤ n) (h11 : n ≤ 11) (hl : R.task.Live live) (hv : lv.size = 32)
    (he : ∀ t, t < R.task.K → rd lv t = live t) (h0 : ∀ x, base R.task + rb R.task n ≤ x → x < nS R.task → a x = 0)
    (hL : Logged R.task e (R.lay cs) a (xb R.task (n + 1)) (lb R.task (n + 1)) sx) (hs : o + lenP (R.task.cnt n) ≤ sx.size) :
    j_popen.Does O [n, o] [sx, z, lv] fun _ out => But (Ico o (o + lenP (R.task.cnt n))) sx (out 0) ∧
      Has (out 0) o (encP (tab (R.task.cnt n) fun j => R.opening n j a - zf (R.task.maskNo live n j))) := by
  obtain ⟨-, -, -, z38, -, z40, -, -, -, -, -, -, z47, z48, -⟩ := hz.places
  exact popen_core O hz hr h4 h11 hl hv he (z47 ▸ hL.x') (z48 ▸ hL.y') (z40 ▸ hL.l') (z38 ▸ hm) ho hs fun j hj => by
    rw [opening_eq hp hR cs h4 hj h0]
theorem psq_spec (live : Nat → Nat) (hs : o + lenP R.task.R ≤ sx.size) :
    j_psq.Does O [o] [sx, z] fun _ out => But (Ico o (o + lenP R.task.R)) sx (out 0) ∧
      Has (out 0) o (encP (tab (R.task.cnt 3) fun j => R.opening 3 j a - zf (R.task.maskNo live 3 j))) := by
  have c := R.task.nzr_cover
  have s := R.task.st_vals
  have d : R.task.wd * nD R.task = R.task.wd * (R.task.nmx + R.task.nun) + R.task.wd * R.task.nzr := by unfold nD; rw [Nat.mul_add]
  exact psq_core O hz hr ha hm ho hs (by omega) fun j => by simp [Par.opening, isrc, Task.maskNo, Task.zj, Task.st, Task.zr]
end Threshold.JPf.Pk
