import MoulinProg.PDef
import Lang.Keep
/-! The packed batch: bounds on the sizes of a task. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem cdiv_le_z (a : Nat) {b : Nat} (hb : 0 < b) : Index.cdiv a b ≤ a :=
  Index.cdiv_le_of_le_mul hb (Nat.le_mul_of_pos_left a hb)
theorem cdiv_lt_z (a : Nat) {b : Nat} (hb : 0 < b) : b * Index.cdiv a b < a + b := by have := Index.mul_cdiv_le a b; omega
theorem max_le_z (a b : Nat) : max a b ≤ a + b := by omega
theorem _root_.Threshold.JCode.j_cdiv.spec (a b : Nat) (ha : a < 2 ^ 60) (hb : 0 < b) (hb' : b < 2 ^ 60) : j_cdiv.Does O [a, b] [] fun r _ => r = Index.cdiv a b := by
  vc_start; vc; rfl
theorem _root_.Threshold.JCode.j_max.spec (a b : Nat) : j_max.Does O [a, b] [] fun r _ => r = max a b := by
  vc_start; vc; split <;> omega
theorem top_eq (T : Task) (e : Nat) : top T e = e + es T := by
  simp only [es, top, xC, xD, xN, xU, xY', xX', xM, xL, xY, xG, xF, xV, xT, xX, xH, xZ, xQ, xB]; omega
theorem task_vals (T : Task) : T.n0 = T.wd * T.nmx + T.R + PM T + 36 ∧ PM T = 3 * T.b + 1642 * T.G ∧ base T + 12 = T.n0 ∧
    nS T = base T + 2 * T.R + T.b + PM T ∧ oU T = oS T + 2816 ∧ oE T = oU T + 648 * T.K + nExt T.K T.w ∧ oS T = T.wd * T.κ * T.nun ∧ oE T ≤ baseW T ∧
    baseW T + 12 = T.n1 ∧ nW T = baseW T + T.κ * T.b ∧ T.n2 = 2816 * T.Kc + 64 ∧ T.nrel = 2 * T.R + lb T 12 := by
  have a := n0_eq T
  refine ⟨a, rfl, by unfold Packed.Lay.base; omega, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [oE, oU, oS, baseW, Task.n1]; omega
  · simp only [baseW, Task.n1]; omega
  · simp [Task.nrel, Task.items, lb]; omega
section
variable (T : Task) (hm : T.m ≤ 128)
include hm
set_option maxHeartbeats 400000 in
theorem task_le : (1 ≤ T.κ ∧ T.κ ≤ 63 ∧ 2 ≤ T.wd ∧ T.wd ≤ 127 ∧ 5 ≤ T.c ∧ T.c ≤ 256 ∧ 1 ≤ T.G ∧ T.G ≤ 80 ∧ 4 ≤ T.K ∧ T.K ≤ 32 ∧ T.K = 4 * T.k ∧
    4 ≤ T.Ka ∧ T.Ka ≤ 8 ∧ T.Kc = T.K + T.Ka ∧ T.b ≤ 90112 ∧ T.R = 4128 * T.c + 356 * T.G ∧ T.fb ≤ 63 ∧ T.fb + 1 = T.f + T.κ ∧ 2 * T.fb + 1 ≤ T.m ∧
    T.wd + T.f = T.m ∧ 2 * T.f + 1 ≤ T.w ∧ T.w ≤ T.m ∧ 1 ≤ T.f ∧ T.M1 + T.M2 ≤ 5983 ∧ 1 ≤ T.M1 ∧ 1 ≤ T.M2 ∧ T.M1 = 972 ∧
    T.wd * T.nmx ≤ 119808 ∧ T.κ * T.b ≤ 111936 ∧ T.κ * (248 * T.G) ≤ 35624 ∧ T.wd * nD T < 2 ^ 21 ∧ nV T ≤ 2 ^ 20 ∧ nS T < 2 ^ 23 ∧
    nW T < 2 ^ 20 ∧ T.nmx ≤ a0 T ∧ T.κ * T.nun ≤ a1 T ∧ T.nmx + T.nun ≤ nD T ∧ es T < 2 ^ 30) ∧
    nF T ≤ 4194000 ∧ nG T ≤ 113000 ∧ T.κ * (T.nmx + T.nun) < 2 ^ 21 ∧ nV T * T.m ≤ 2 ^ 26 ∧ mx T + 4096 < 2 ^ 25 - 2 ^ 19 := by
  obtain ⟨hκ, hwd, h5, hc, hG, hK, hKc, hb, hκc, hκG⟩ := T.sizes hm
  obtain ⟨c1, c2, -⟩ := T.largest_counts hm
  have V := task_vals T
  have hM := T.M2_le hm
  have p3 := T.M1_eq
  have eb := T.b_eq
  have eW : T.wd + T.f = T.m ∧ T.fb + 1 = T.f + T.κ ∧ 2 * T.fb + 1 ≤ T.m ∧ 4 ≤ T.Ka ∧ T.Ka ≤ 8 := by
    have := T.hκ; have := T.hm; have := T.hk; unfold Task.wd Task.fb Task.Ka Task.K; omega
  have k1 := T.hf; have k2 := T.hκ; have k4 := T.hw; have k5 := T.hwm; have k6 := T.hk
  have eK : T.K = 4 * T.k := rfl
  have eC : T.Kc = T.K + T.Ka := rfl
  have eR : T.R = 4128 * T.c + 356 * T.G := rfl
  have g1 : 1 ≤ T.G := Nat.pos_of_ne_zero fun e => by have := T.coverG; rw [e] at this; omega
  have w1 : T.wd * T.nmx ≤ 256 * 468 := by
    have : T.wd * T.nmx = T.c * (T.wd * Index.cdiv (11 * T.K) T.wd) := by unfold Task.nmx; grind
    rw [this, hK]; exact Nat.mul_le_mul hc (Task.pad_le T.wd hwd)
  have w2 : T.κ * T.b ≤ 111936 := by
    have h6 : T.κ * T.b = 11 * (T.κ * T.c * T.K) := by unfold Task.b; grind
    have h7 : T.κ * T.c * T.K ≤ 318 * 32 := Nat.mul_le_mul hκc (Nat.le_of_eq hK)
    omega
  have w3 : T.κ * (248 * T.G) = 248 * (T.κ * T.G) := by grind
  have w4 : T.wd * T.nun < 11 * T.c * T.Kc + 246 * T.G + T.wd := cdiv_lt_z _ T.wd_pos
  have w5 : 11 * T.c * T.Kc ≤ 11 * 256 * 40 := Nat.mul_le_mul (by omega) (Nat.le_of_eq hKc)
  have w6 : T.wd * T.nzr < T.st 12 + T.wd := cdiv_lt_z _ T.wd_pos
  have w7 := st12 T
  have w8 : T.wd * nD T = T.wd * T.nmx + T.wd * T.nun + T.wd * T.nzr := by unfold nD; grind
  have w9 : T.n1 ≤ 400000 := by
    have h2 : T.wd * T.κ * T.nun ≤ T.κ * (11 * T.c * T.Kc + 246 * T.G + 126) := by
      rw [Nat.mul_comm T.wd, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : T.κ * (11 * T.c * T.Kc + 246 * T.G + 126) = 11 * (T.κ * T.c * T.Kc) + 246 * (T.κ * T.G) + 126 * T.κ := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm T.κ, Nat.mul_comm T.κ 126]
    have h4 : T.κ * T.c * T.Kc ≤ 318 * 40 := Nat.mul_le_mul hκc (Nat.le_of_eq hKc)
    have h8 : nExt T.K T.w = 240 := rfl
    keep_only h2 h3 h4 h8 hM p3 hK hκ hκG
    unfold Task.n1; omega
  have x0 : T.wd * a0 T < T.n0 + T.wd := cdiv_lt_z _ T.wd_pos
  have x1 : T.wd * a1 T < T.n1 + T.wd := cdiv_lt_z _ T.wd_pos
  have x2 : T.wd * a2 T < T.n2 + T.wd := cdiv_lt_z _ T.wd_pos
  have y0 : T.n0 ≤ T.wd * a0 T := Index.le_mul_cdiv _ T.wd_pos
  have y1 : T.n1 ≤ T.wd * a1 T := Index.le_mul_cdiv _ T.wd_pos
  have q : ∀ x y, y ≤ T.wd → x * y ≤ T.wd * x := fun x y h => by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h
  have u0 := q (a0 T) 2 (by omega); have u1 := q (a1 T) 2 (by omega); have u2 := q (a2 T) 2 (by omega); have u3 := q (nD T) 2 (by omega)
  have v0 := q (a0 T) (T.m - T.fb - 1) (by omega); have v1 := q (a1 T) (T.w - T.f - 1) (by omega)
  have v2 := q (a2 T) (T.w - T.f - 1) (by omega); have v3 := q (nD T) (T.κ - 1) (by omega)
  have s1 := nS_comb T; have s2 := nW_comb T
  have n1 : T.nmx ≤ a0 T := Nat.le_of_mul_le_mul_left (show T.wd * T.nmx ≤ T.wd * a0 T by omega) T.wd_pos
  have n2 : T.κ * T.nun ≤ a1 T := Nat.le_of_mul_le_mul_left (show T.wd * (T.κ * T.nun) ≤ T.wd * a1 T by rw [← Nat.mul_assoc]; omega) T.wd_pos
  have n3 : T.nmx + T.nun ≤ nD T := by unfold nD; omega
  have n4 : T.κ * (T.nmx + T.nun) ≤ T.wd * nD T := Nat.mul_le_mul (show T.κ ≤ T.wd by omega) n3
  have n5 : nV T ≤ 2 ^ 20 := by unfold nV; omega
  have n6 : nV T * T.m ≤ 2 ^ 26 := by
    have q2 : ∀ x, x * T.m ≤ 2 * (T.wd * x) := fun x => by
      rw [← Nat.mul_assoc, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have e : nV T = a0 T ∨ nV T = a1 T ∨ nV T = a2 T ∨ nV T = nD T := by unfold nV; omega
    have := q2 (nV T)
    rcases e with e | e | e | e <;> rw [e] at this ⊢ <;> omega
  have n7 : nF T ≤ 4194000 := by unfold nF; omega
  have n8 : nG T ≤ 113000 := by unfold nG; omega
  have n9 : es T < 2 ^ 30 := by
    simp only [es, top, xC, xD, xN, xU, xY', xX', xM, xL, xY, xG, xF, xV, xT, xX, xH, xZ, xQ, xB, xb, lb]; omega
  have n10 : mx T + 4096 < 2 ^ 25 - 2 ^ 19 := by unfold mx; omega
  refine ⟨⟨k2, hκ, by omega, hwd, h5, hc, g1, hG, by omega, by omega, eK, by omega, by omega, eC, hb, eR, by omega, by omega, by omega, by omega, k4, k5,
    k1, by omega, by omega, by omega, p3, w1, w2, by omega, by omega, n5, by omega, by omega, n1, n2, n3, n9⟩, n7, n8, by omega, n6, n10⟩
theorem sizes_le :
    1 ≤ T.κ ∧ 2 ≤ T.wd ∧ T.fb + 1 ≤ T.m ∧ T.f + 1 ≤ T.w ∧ T.f ≤ T.m ∧ 12 ≤ T.n0 ∧ 12 ≤ T.n1 ∧ 1 ≤ T.M1 ∧ T.f ≤ 63 ∧ T.κ ≤ 63 ∧ T.K ≤ 32 ∧ T.w ≤ 128 ∧
    T.fb ≤ 63 ∧ T.c ≤ 256 ∧ T.G ≤ 80 ∧ T.wd ≤ 127 ∧ T.b ≤ 90112 ∧ T.Ka ≤ 8 ∧ T.Kc ≤ 40 ∧ T.R ≤ 2 ^ 22 ∧ T.nmx ≤ 2 ^ 22 ∧ T.nun ≤ 2 ^ 22 ∧
    nD T ≤ 2 ^ 22 ∧ PM T ≤ 2 ^ 22 ∧ T.M1 ≤ 2 ^ 22 ∧ T.M2 ≤ 2 ^ 22 ∧ T.n0 ≤ 2 ^ 22 ∧ T.n1 ≤ 2 ^ 22 ∧ T.n2 ≤ 2 ^ 22 ∧ oS T ≤ 2 ^ 22 ∧ oU T ≤ 2 ^ 22 ∧
    base T ≤ 2 ^ 22 ∧ nS T ≤ 2 ^ 23 ∧ baseW T ≤ 2 ^ 22 ∧ nW T ≤ 2 ^ 22 ∧ xb T 12 ≤ 2 ^ 22 ∧ lb T 12 ≤ 2 ^ 22 ∧ a0 T ≤ 2 ^ 22 ∧ a1 T ≤ 2 ^ 22 ∧
    a2 T ≤ 2 ^ 22 ∧ nF T ≤ 2 ^ 22 ∧ nG T ≤ 2 ^ 22 ∧ nV T ≤ 2 ^ 22 := by
  obtain ⟨L, l1, l2, -⟩ := task_le T hm
  have V := task_vals T
  have : a0 T ≤ nV T ∧ a1 T ≤ nV T ∧ a2 T ≤ nV T ∧ nD T ≤ nV T := by unfold nV; omega
  have : T.nun ≤ T.κ * T.nun := Nat.le_mul_of_pos_left _ T.κ_pos
  simp only [xb, lb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem pdims_le {x : Nat} (hx : x < 2 ^ 40) :
    1 ≤ T.κ ∧ 2 ≤ T.wd ∧ T.fb + 1 ≤ T.m ∧ T.f + 1 ≤ T.w ∧ T.f ≤ T.m ∧ 12 ≤ T.n0 ∧ 12 ≤ T.n1 ∧ 1 ≤ T.M1 ∧ T.f ≤ 63 ∧ T.κ ≤ 63 ∧ T.K ≤ 32 ∧ T.w ≤ 128 ∧
    T.fb ≤ 63 ∧ T.c ≤ 256 ∧ T.G ≤ 80 ∧ T.wd ≤ 127 ∧ T.b ≤ 90112 ∧ T.Ka ≤ 8 ∧ T.Kc ≤ 40 ∧ T.R ≤ 2 ^ 22 ∧ T.nmx ≤ 2 ^ 22 ∧ T.nun ≤ 2 ^ 22 ∧
    nD T ≤ 2 ^ 22 ∧ PM T ≤ 2 ^ 22 ∧ T.M1 ≤ 2 ^ 22 ∧ T.M2 ≤ 2 ^ 22 ∧ T.n0 ≤ 2 ^ 22 ∧ T.n1 ≤ 2 ^ 22 ∧ T.n2 ≤ 2 ^ 22 ∧ oS T ≤ 2 ^ 22 ∧ oU T ≤ 2 ^ 22 ∧
    base T ≤ 2 ^ 22 ∧ nS T ≤ 2 ^ 23 ∧ baseW T ≤ 2 ^ 22 ∧ nW T ≤ 2 ^ 22 ∧ xb T 12 ≤ 2 ^ 22 ∧ lb T 12 ≤ 2 ^ 22 ∧ a0 T ≤ 2 ^ 22 ∧ a1 T ≤ 2 ^ 22 ∧
    a2 T ≤ 2 ^ 22 ∧ nF T ≤ 2 ^ 22 ∧ nG T ≤ 2 ^ 22 ∧ nV T ≤ 2 ^ 22 ∧ xB T x < 2 ^ 41 ∧ xQ T x < 2 ^ 41 ∧ xZ T x < 2 ^ 41 ∧ xH T x < 2 ^ 41 ∧
    xX T x < 2 ^ 41 ∧ xY T x < 2 ^ 41 ∧ xL T x < 2 ^ 41 ∧ xM T x < 2 ^ 41 ∧ xX' T x < 2 ^ 41 ∧ xY' T x < 2 ^ 41 ∧ xU T x < 2 ^ 41 ∧ xN T x < 2 ^ 41 ∧
    xD T x < 2 ^ 41 ∧ xC T x < 2 ^ 41 ∧ xT T x < 2 ^ 41 ∧ xV T x < 2 ^ 41 ∧ xF T x < 2 ^ 41 ∧ xG T x < 2 ^ 41 := by
  have c : xB T x ≤ xQ T x ∧ xQ T x ≤ xZ T x ∧ xZ T x ≤ xH T x ∧ xH T x ≤ xX T x ∧ xX T x ≤ xY T x ∧ xY T x ≤ xL T x ∧ xL T x ≤ xM T x ∧ xM T x ≤ xX' T x ∧ xX' T x ≤ xY' T x ∧ xY' T x ≤ xU T x ∧ xU T x ≤ xN T x ∧ xN T x ≤ xD T x ∧ xD T x ≤ xC T x ∧ xX T x ≤ xT T x ∧ xT T x ≤ xV T x ∧ xV T x ≤ xF T x ∧ xF T x ≤ xG T x :=
    ⟨Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..⟩
  have d : xC T x ≤ top T x ∧ xG T x ≤ top T x := by unfold top; omega
  have E := top_eq T x
  have : es T < 2 ^ 30 := by have := (task_le T hm).1; omega
  simp only [sizes_le T hm, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
/-- All sizes and places, for a room from e on. -/
theorem dims_lt {e me : Nat} (h1 : me < T.m) (he : e < 2 ^ 40) : ∀ x ∈ dims T e me, x < 2 ^ 41 := by
  have S := pdims_le T hm he
  have L : es T < 2 ^ 30 ∧ mx T < 2 ^ 25 := by have := task_le T hm; omega
  have bT := nKit_le (K := T.K)
  have bX := nExt_le (K := T.K) (w := T.w) (by omega)
  simp only [dims, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
end
end Threshold.JPf.Pk
