import MoulinProg.PBasic1
/-! The packed batch: numbers of values, relations, products and masks. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem lb_step (T : Task) {n : Nat} (h4 : 4 ≤ n) (h11 : n ≤ 11) : lb T (n + 1) = lb T n + T.cnt n ∧ lb T (n + 1) ≤ 5 * T.b + 1890 * T.G ∧
    xb T n = lb T n + (if 4 < n then 11 * T.b else 0) + (if 5 < n then 9 * T.b else 0) + (if 7 < n then 448 * T.G else 0) +
      (if 8 < n then 1764 * T.G else 0) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  all_goals simp [lb, xb, Task.cnt, Task.zr]; omega
theorem st_z (T : Task) {n : Nat} (h4 : 4 ≤ n) (h11 : n ≤ 11) :
    T.st n + (if 5 < n then T.b else 0) + (if 6 < n then T.b else 0) = T.R + lb T n ∧ T.R ≤ T.st n ∧ T.st n ≤ T.R + PM T := by
  have s := T.st_vals
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  all_goals simp [lb, PM]; omega
section
variable {T : Task} {e me : Nat} {z : Vec} (h : Dims T e me z)
include h
theorem pcnt_spec {n : Nat} (h3 : 3 ≤ n) (h11 : n ≤ 11) : j_pcnt.Does O [n] [z] fun r _ => r = T.cnt n ∧ r < 2 ^ 21 := by
  obtain ⟨-, -, -, -, -, -, -, -, z8, -, z10, z11, -⟩ := h.get
  obtain ⟨-, -, -, -, -, c128, -, g16, -, -, -, -, -, -, b45, eR, -⟩ := h.le
  vc_start; vc
  iterate 8 all_goals first | vc_split | skip
  all_goals vc; (first | subst hc | obtain rfl : n = 3 := by omega); simp only [Task.cnt, Task.zr]; omega
theorem plb_spec {n : Nat} (h12 : n ≤ 12) : j_plb.Does O [n] [z] fun r _ => r = lb T n ∧ r < 2 ^ 21 := by
  by_cases h4 : n < 4
  · obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    all_goals vc_start; vc; vc_unroll; vc; first | exact ⟨rfl, by decide⟩ | rfl
  obtain ⟨-, -, -, -, -, -, -, g16, -, -, -, -, -, -, b45, -⟩ := h.le
  vc_start; vc
  vc_for r = lb T k ∧ r < 2 ^ 20
  · first | exact ⟨rfl, by decide⟩ | rfl
  · have a := lb_step T lo_k (by omega)
    vc_call (pcnt_spec O h (by omega) (by omega))
    vc; omega
  · vc; omega
theorem pmb_spec {n : Nat} (h4 : 4 ≤ n) (h11 : n ≤ 11) : j_pmb.Does O [n] [z] fun r _ => r = T.st n - T.R ∧ T.R ≤ T.st n ∧ r ≤ PM T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, z10, -⟩ := h.get
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b45, -⟩ := h.le
  have a := st_z T h4 h11
  vc_start
  vc_call (plb_spec O h (by omega))
  rw [← z10] at a
  vc <;> omega
theorem pxb_spec {n : Nat} (h11 : n ≤ 11) : j_pxb.Does O [n] [z] fun r _ => r = xb T n ∧ r < 2 ^ 22 := by
  obtain ⟨-, -, -, -, -, -, -, -, z8, -, z10, -⟩ := h.get
  obtain ⟨-, -, -, -, -, -, -, g16, -, -, -, -, -, -, b45, -⟩ := h.le
  have a : xb T n = lb T n + (if 4 < n then 11 * T.b else 0) + (if 5 < n then 9 * T.b else 0) + (if 7 < n then 448 * T.G else 0) +
      (if 8 < n then 1764 * T.G else 0) ∧ xb T n < 2 ^ 22 := by
    by_cases c : 4 ≤ n
    · have := (lb_step T c h11).2.2
      refine ⟨this, ?_⟩
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
      all_goals simp only [xb]; omega
    · obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      all_goals exact ⟨rfl, Nat.two_pow_pos 22⟩
  vc_start
  vc_call (plb_spec O h (by omega))
  rw [← z10, ← z8] at a
  vc; omega
theorem ptos_spec {n : Nat} {R : Par} (e : R.task = T) (hn : n < 256) : j_ptos.Does O [n] [z] fun r _ => r = R.toS n ∧ r < 2 ^ 22 := by
  obtain ⟨-, -, -, -, -, -, -, -, z8, -, -, z11, -⟩ := h.get
  obtain ⟨-, -, -, -, -, c128, -, g16, -, -, -, -, -, -, b45, eR, -⟩ := h.le
  have C : T.cnt 6 = T.b + 187 * T.G := rfl
  unfold Par.toS; rw [e]
  vc_start; vc; vc_split
  · vc; rw [if_pos hc]; omega
  vc_split
  · vc; rw [if_neg (by omega), if_pos (by omega)]; omega
  vc_split
  · vc_call (pcnt_spec O h (by omega) (by omega))
    vc; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · vc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; first | done | exact ⟨rfl, by decide⟩
theorem pmx_spec {x : Nat} (hx : x < T.b) : j_pmx.Does O [x] [z] fun r _ => r = T.mx x ∧ r < T.wd * T.nmx := by
  obtain ⟨-, -, -, -, -, -, -, z7, -, z9, -⟩ := h.get
  obtain ⟨-, -, w4, w127, c5, c128, -, -, -, -, -, -, -, -, b45, -⟩ := h.le
  have b : x < 122880 := by omega
  vc_start; vc
  rw [z7, z9]; exact ⟨rfl, T.mx_lt hx⟩
theorem pun_spec {n g : Nat} (hn : n < T.wd * T.nun) (hg : g < T.κ) : j_pun.Does O [n, g] [z] fun r _ => r = T.un n g ∧ r < oS T := by
  obtain ⟨-, -, z2, -, -, -, -, -, -, z9, -⟩ := h.get
  obtain ⟨-, k63, w4, w127, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, wD, -, -, -, -, -, hnD, -⟩ := h.le
  have : T.wd * T.nun ≤ T.wd * nD T := Nat.mul_le_mul_left _ (by omega)
  have b : n < 2 ^ 22 := by omega
  have b' : g < 64 := by omega
  vc_start; vc
  rw [z2, z9]; exact ⟨rfl, T.un_lt hn hg⟩
variable {lv : Vec} {live : Nat → Nat} (hl : T.Live live) (hv : lv.size = 32) (he : ∀ a, a < T.K → rd lv a = live a)
theorem pnp_spec {n j : Nat} (hj : j < 2 ^ 30) : j_pnp.Does O [n, j] [z] fun r _ => r = np T n j ∧ r ≤ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, z8, -, z10, -⟩ := h.get
  obtain ⟨-, -, -, -, -, -, -, g16, -, -, -, -, -, -, b45, -⟩ := h.le
  unfold np; rw [← z8, ← z10]
  vc_start; vc
  all_goals (try simp only [hr]); (repeat' split) <;> omega
theorem pres_spec {s : Vec} {a : Nat → FP} {k : Nat} (hr : Room T e s) (ha : W8 s e (nS T + 12) a) (hk : k < PM T) :
    j_pres.Does O [k] [s, z] fun r _ => r = (res T a k).val := by
  obtain ⟨-, -, -, -, -, -, -, -, z8, z9, z10, z11, -, -, z14, -, -, -, -, -, -, -, z24, -⟩ := h.get
  obtain ⟨-, -, -, w127, -, c128, -, g16, -, -, -, -, -, -, b45, eR, -, -, -, -, -, -, -, -, -, -, -, wn, -, -, -, -, hnS, -⟩ := h.le
  obtain ⟨vn0, vPM, vb, vS, -⟩ := h.vals
  have Z := h.places.1
  have m : rd z 9 * rd z 14 = T.wd * T.nmx := by rw [z9, z14]
  have a1 := ha.1; have bs := hr.bnd; have ss := hr.small
  have e1 : rd z 9 * rd z 14 + rd z 11 + k = imask T k := by unfold imask; omega
  have e2 : (rd z 24 + 2 * rd z 11 + if k < 3 * rd z 10 + 356 * rd z 8 then k else rd z 10 + k) = iret T k := by
    rw [z24, z11, z10, z8]; rfl
  have l1 : imask T k < nS T := by omega
  have l2 : iret T k < nS T := by rw [← e2]; split <;> omega
  have u := ha.2 (imask T k) (by omega)
  have v := ha.2 (iret T k) (by omega)
  have n14 : T.nmx ≤ 152320 := Nat.le_trans (Nat.le_mul_of_pos_left _ T.wd_pos) wn
  have k' : k < 2 ^ 20 := by omega
  have b24 : base T < 2 ^ 23 := by omega
  vc_start
  vc_call args (j_pw.spec O s e (imask T k) bs (by omega) ss) (by simp only [e1, Z])
  vc_call args (j_pw.spec O s e (iret T k) bs (by omega) ss) (by simp only [e2, Z])
  rw [u] at h_j_pw_0; rw [v] at h_j_pw
  vc_call (j_add.spec (p := Fields.P) O _ _ Md.P (h_j_pw_0.1 ▸ val_lt _) (h_j_pw.1 ▸ val_lt _))
  vc
  rw [h_j_pw_0.1, h_j_pw.1, nat_val, nat_val] at h_j_add
  rw [res, ← h_j_add.2, val_nat h_j_add.1]
include hl hv he
theorem pn6_spec {x : Nat} (hx : x < T.b) : j_pn6.Does O [x] [z, lv] fun r _ => r = T.n6 live x ∧ r < T.wd * T.nun := by
  obtain ⟨-, -, -, -, -, -, -, z7, -⟩ := h.get
  obtain ⟨-, -, -, -, c5, c128, -, -, -, K32, -, -, a8, Kc, b45, -⟩ := h.le
  have a := T.att_lt hx
  have b := he _ a
  have c := hl.lt _ a
  have d := T.n6_lt hl hx; have d' := T.nun_cover
  rw [← z7] at a b c
  have c' : rd lv (x / (15 * rd z 7)) < 41 := by omega
  have x' : x < 122880 := by omega
  vc_start; vc
  rw [b, z7]; exact ⟨rfl, Nat.lt_of_lt_of_le d (by omega)⟩
theorem pmaskno_spec {n j : Nat} (h4 : 4 ≤ n) (hj : j < T.cnt n) :
    j_pmaskno.Does O [n, j, T.st n] [z, lv] fun r _ => r = T.maskNo live n j ∧ r < T.wd * nD T := by
  obtain ⟨-, -, -, -, -, -, -, z7, z8, z9, z10, -, -, z13, z14, z15, -⟩ := h.get
  obtain ⟨-, -, -, w127, -, c128, -, g16, -, K32, -, -, a8, Kc, b45, eR, -, -, -, -, -, -, -, -, -, -, -, -, -, -, wD, -, -, -, -, -, hnD, -⟩ := h.le
  obtain ⟨-, vPM, -⟩ := h.vals
  have m := T.maskNo_lt hl hj
  have n11 : n ≤ 11 := by have := T.cnt_cases hj; omega
  have a := (st_z T h4 n11).2; have b := lb_step T h4 n11
  have s1 : T.st n < 2 ^ 21 := by omega
  have j1 : j < 2 ^ 21 := by omega
  have d1 : nD T ≤ T.wd * nD T := Nat.le_mul_of_pos_left _ T.wd_pos
  have d2 : T.nmx < 2 ^ 22 ∧ T.nun < 2 ^ 22 ∧ T.Kc ≤ 40 := by omega
  clear a b
  refine Proc.Does.mono (P := fun r _ => r = T.maskNo live n j) ?_ fun r _ e => ⟨e, e ▸ m⟩
  unfold Task.maskNo Task.zj Task.n11
  vc_start; vc
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hc_0, ← z9, ← z14, ← z15]; omega
  · vc_call (pmx_spec O h (by omega))
    vc; rw [if_pos (by omega)]; omega
  · vc_call (pn6_spec O h hl hv he (by omega))
    have : T.wd * T.nun ≤ T.wd * nD T := Nat.mul_le_mul_left _ (by omega)
    vc; rw [if_neg (by omega), if_pos (by omega), ← z9, ← z14]; omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), ← z9, ← z14, ← z7, ← z13, ← z8]; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), ← z9, ← z14, ← z15]; omega
end
end Threshold.JPf.Pk
