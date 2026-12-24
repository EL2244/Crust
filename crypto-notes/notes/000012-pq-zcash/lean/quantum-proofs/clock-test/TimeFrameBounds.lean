import Mathlib
import ShortTest

open Finset Real

/-! The clock bound (clock_potential_bound), the energy of a measured state (marked_form_bound) and the advantage of the test (short_test_accept), over a real inner-product space, in the frame of time T_0. M is the set of marked times, and r counts the points that the output names. -/
namespace RealClock
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Proj (P : E →ₗ[ℝ] E) : Prop where
  sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  idem : ∀ x, P (P x) = P x
theorem Proj.sq {P : E →ₗ[ℝ] E} (h : Proj P) (x : E) : ⟪x, P x⟫ = ‖P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, h.sym, h.idem]
theorem Proj.pyth {P : E →ₗ[ℝ] E} (h : Proj P) (x : E) : ‖x - P x‖^2 = ‖x‖^2 - ‖P x‖^2 := by
  rw [norm_sub_sq_real, h.sq]; ring
theorem Proj.le {P : E →ₗ[ℝ] E} (h : Proj P) (x : E) : ‖P x‖^2 ≤ ‖x‖^2 := by nlinarith [h.pyth x, sq_nonneg ‖x - P x‖]
theorem two (x y : E) {c : ℝ} (hc : 0 < c) : 2 * |⟪x, y⟫| ≤ c * ‖x‖^2 + ‖y‖^2 / c := by
  have := abs_real_inner_le_norm x y
  rw [add_div' _ _ _ hc.ne', le_div_iff₀ hc]; nlinarith [sq_nonneg (c * ‖x‖ - ‖y‖)]
theorem VP {P V : E →ₗ[ℝ] E} (hP : Proj P) (hV : Proj V) {v : ℝ} (h : ∀ x, P (V (P x)) = v • P x) (x : E) :
    ‖V (P x)‖^2 = v * ‖P x‖^2 := by
  rw [← hV.sq, hP.sym, h, inner_smul_right, hP.sq]
theorem spread {P V : E →ₗ[ℝ] E} (hP : Proj P) (hV : Proj V) {v : ℝ} (v0 : 0 ≤ v) (v1 : v < 1)
    (h : ∀ x, P (V (P x)) = v • P x) (y : E) : |‖V y‖^2 - ‖V (y - P y)‖^2 - v/2 * ‖y‖^2| ≤ √v * ‖y‖^2 := by
  have a := VP hP hV h y; have b := hP.pyth y; have c := hP.pyth (V (P y))
  have e : ‖V y‖^2 = ‖V (P y)‖^2 + 2 * ⟪V (P y), V (y - P y)⟫ + ‖V (y - P y)‖^2 := by
    rw [← norm_add_sq_real, ← map_add]; simp
  have k : ⟪V (P y), V (y - P y)⟫ = ⟪V (P y) - P (V (P y)), y - P y⟫ := by
    rw [← hV.sym, hV.idem, inner_sub_left, hP.sym (V _), map_sub, hP.idem]; simp
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (V (P y) - P (V (P y))) (y - P y)) 2
  rw [sq_abs, mul_pow, c, ← k, h, norm_smul, mul_pow, norm_eq_abs, sq_abs, a] at cs
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt v0, e, a, show ‖y‖^2 = ‖P y‖^2 + ‖y - P y‖^2 by linarith]
  generalize ⟪V (P y), V (y - P y)⟫ = K at *; generalize ‖P y‖^2 = A at *; generalize ‖y - P y‖^2 = B at *
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 v1)
  nlinarith [mul_nonneg v0 (sq_nonneg ((1-v)*(A-B)/2 - 2*K)), mul_nonneg (mul_nonneg v0 (sub_pos.2 v1).le) (sq_nonneg (A-B))]

/-- one block (key, j, y_j): P t = |+><+|, P' t = uniform on valid, X t = "step t queries it" (t < T0), "the output names it" (T0) -/
structure Block (T0 : ℕ) (v : ℝ) (V Pi : E →ₗ[ℝ] E) (P P' X : ℕ → E →ₗ[ℝ] E) : Prop where
  hV : Proj V
  hPi : Proj Pi
  hP : ∀ t, Proj (P t)
  hP' : ∀ t, Proj (P' t)
  hX : ∀ t, Proj (X t)
  dens : ∃ v', 0 ≤ v' ∧ v' ≤ v ∧ ∀ t x, P t (V (P t x)) = v' • P t x
  P'V : ∀ t x, P' t (V (P t x)) = V (P t x)
  XV : ∀ t x, X t (V x) = V (X t x)
  XP : ∀ t x, X t (P t x) = P t (X t x)
  XP1 : ∀ t < T0, ∀ x, X t (P (t+1) x) = P (t+1) (X t x)
  off : ∀ t < T0, ∀ x, X t x = 0 → P (t+1) x = P t x
  XX : ∀ t < T0, ∀ x, X t (X (t+1) x) = X (t+1) (X t x)
  PiV : ∀ x, Pi (V x) = Pi x
  PiX : ∀ x, Pi (X T0 x) = Pi x
/-- <H_z> on lists -/
noncomputable def H (M : Finset ℕ) (T : ℕ) (pg : ℝ) (Pi : E →ₗ[ℝ] E) (P' : ℕ → E →ₗ[ℝ] E) (ψ : ℕ → E) : ℝ :=
  0.499/2 * ∑ t ∈ range T, ‖ψ (t+1) - ψ t‖^2 + 0.499 * ‖ψ T - Pi (ψ T)‖^2 + pg * ∑ t ∈ M, ‖P' t (ψ t)‖^2
noncomputable def ip (T : ℕ) (ψ χ : ℕ → E) : ℝ := ∑ t ∈ range (T+1), ⟪ψ t, χ t⟫
noncomputable def J (T : ℕ) (u : E) : ℕ → E := fun _ => (1 / √(T+1:ℝ)) • u
/-- The marks M contain every time at which, or one step before which, X can hold. -/
def Marks (T0 : ℕ) (M : Finset ℕ) (X : ℕ → E →ₗ[ℝ] E) : Prop :=
  M ⊆ range (T0+1) ∧ ∀ t ≤ T0, t ∉ M → X t = 0 ∧ ∀ s, t = s + 1 → X s = 0
variable {T0 T : ℕ} {M : Finset ℕ} {v : ℝ} {V Pi : E →ₗ[ℝ] E} {P P' X : ℕ → E →ₗ[ℝ] E}
theorem Block.off' (h : Block T0 v V Pi P P' X) {t} (ht : t < T0) (φ : E) : P (t+1) (φ - X t φ) = P t (φ - X t φ) :=
  h.off t ht _ (by rw [map_sub, (h.hX t).idem, sub_self])
theorem Block.vp (h : Block T0 v V Pi P P' X) (t x) : ‖V (P t x)‖^2 ≤ v * ‖x‖^2 := by
  obtain ⟨v', a, b, c⟩ := h.dens
  rw [VP (h.hP t) h.hV (c t)]; exact mul_le_mul b ((h.hP t).le x) (sq_nonneg _) (a.trans b)
theorem Block.step (h : Block T0 v V Pi P P' X) {t} (ht : t < T0) (φ : E) :
    ‖V (φ - P (t+1) φ)‖^2 ≤ ‖V (φ - P t φ)‖^2 + min 1 (2 * √v) * ‖X t φ‖^2 := by
  have a := (h.hX t).pyth (V (φ - P (t+1) φ)); have b := (h.hX t).pyth (V (φ - P t φ))
  have o := h.off' ht φ
  rw [h.XV, map_sub (X t), h.XP1 t ht] at a; rw [h.XV, map_sub (X t), h.XP] at b
  have e : V (φ - P (t+1) φ) - V (X t φ - P (t+1) (X t φ)) = V (φ - P t φ) - V (X t φ - P t (X t φ)) := by
    rw [← map_sub, ← map_sub]; congr 1; rw [map_sub, map_sub] at o
    rw [sub_sub_sub_comm, o, sub_sub_sub_comm]
  rw [e] at a
  have one : ‖V (X t φ - P (t+1) (X t φ))‖^2 ≤ ‖X t φ‖^2 := by
    nlinarith [h.hV.le (X t φ - P (t+1) (X t φ)), (h.hP (t+1)).pyth (X t φ), sq_nonneg ‖P (t+1) (X t φ)‖]
  rcases le_total 1 (2 * √v) with m | m
  · rw [min_eq_left m]; nlinarith [sq_nonneg ‖V (X t φ - P t (X t φ))‖]
  · rw [min_eq_right m]
    obtain ⟨v', a0, b0, c⟩ := h.dens
    have v1 : v' < 1 := by nlinarith [sq_sqrt (a0.trans b0), sqrt_nonneg v]
    have s1 := abs_le.1 (spread (h.hP t) h.hV a0 v1 (c t) (X t φ))
    have s2 := abs_le.1 (spread (h.hP (t+1)) h.hV a0 v1 (c (t+1)) (X t φ))
    nlinarith [mul_le_mul_of_nonneg_right (sqrt_le_sqrt b0) (sq_nonneg ‖X t φ‖)]
theorem Block.mass (h : Block T0 v V Pi P P' X) {φ : E} (h0 : P 0 φ = φ) (t) (ht : t ≤ T0) :
    ‖V (φ - P t φ)‖^2 ≤ min 1 (2 * √v) * ∑ s ∈ range t, ‖X s φ‖^2 := by
  induction t with
  | zero => simp [h0]
  | succ t ih => rw [sum_range_succ]; linarith [h.step (t := t) ht φ, ih (by omega)]
noncomputable def w' (T0 : ℕ) (V : E →ₗ[ℝ] E) (P X : ℕ → E →ₗ[ℝ] E) (φ : E) (t : ℕ) : E :=
  V (φ - P (min t T0) φ) + V (P (min t T0) (X (min t T0) φ))
noncomputable def g (V : E →ₗ[ℝ] E) (P X : ℕ → E →ₗ[ℝ] E) (φ : E) : ℕ → E
  | 0 => V (P 0 (X 0 φ))
  | t+1 => V (P (t+1) (X (t+1) φ - X t φ))
theorem Block.parts (h : Block T0 v V Pi P P' X) {φ : E} (h0 : P 0 φ = φ) (ψ : ℕ → E) (n) :
    ⟪ψ n, w' T0 V P X φ n⟫ = ∑ t ∈ range n, ⟪ψ (t+1) - ψ t, w' T0 V P X φ t⟫ + ∑ t ∈ range (min n T0 + 1), ⟪ψ t, g V P X φ t⟫ := by
  induction n with
  | zero => simp [w', g, h0]
  | succ n ih =>
    rw [sum_range_succ, inner_sub_left, ih]
    rcases lt_or_ge n T0 with c | c
    · have e : w' T0 V P X φ (n+1) = w' T0 V P X φ n + g V P X φ (n+1) := by
        have o := h.off' c φ
        simp only [w', g, min_eq_left c.le, min_eq_left (Nat.succ_le_of_lt c), ← map_add]; congr 1
        simp only [map_sub] at o ⊢
        rw [eq_add_of_sub_eq o]; abel
      rw [e, inner_add_right, min_eq_left c.le, min_eq_left (Nat.succ_le_of_lt c), sum_range_succ _ (n+1)]; ring
    · simp only [w', min_eq_right c, min_eq_right (Nat.le_succ_of_le c)]; ring
theorem Block.src (h : Block T0 v V Pi P P' X) (φ : E) (n) (hn : n ≤ T0) :
    ∑ t ∈ range (n+1), ‖g V P X φ t‖^2 ≤ v * (2 * ∑ t ∈ range n, ‖X t φ‖^2 + ‖X n φ‖^2) := by
  induction n with
  | zero => simpa [g] using h.vp 0 _
  | succ n ih =>
    have v0 : 0 ≤ v := by obtain ⟨v', a, b, -⟩ := h.dens; linarith
    have a := h.vp (n+1) (X (n+1) φ - X n φ)
    have b : ⟪X (n+1) φ, X n φ⟫ = ‖X n (X (n+1) φ)‖^2 := by
      rw [← (h.hX n).sq, h.XX n hn, ← (h.hX (n+1)).sym (X (n+1) φ), (h.hX (n+1)).idem]
    rw [norm_sub_sq_real, b] at a
    rw [sum_range_succ, sum_range_succ (fun t => ‖X t φ‖^2) n, g]
    nlinarith [ih (by omega), mul_nonneg v0 (sq_nonneg ‖X n (X (n+1) φ)‖)]
theorem Block.node (h : Block T0 v V Pi P P' X) (hM : Marks T0 M X) (hT : T0 ≤ T) {φ : E} (h0 : P 0 φ = φ) (ψ : ℕ → E) {pg c : ℝ} (p0 : 0 < pg) (c0 : 0 < c) :
    2 * ⟪ψ T, Pi φ⟫ ≤ c * H M T pg Pi P' ψ +
      (2/0.499 * ∑ t ∈ range (T+1), ‖w' T0 V P X φ t‖^2 + (∑ t ∈ range (T0+1), ‖g V P X φ t‖^2) / pg) / c := by
  have u : Pi (w' T0 V P X φ T) = Pi φ := by
    rw [w', min_eq_right hT, map_add, h.PiV, h.PiV, ← h.XP, h.PiX, map_sub]; abel
  have e := h.parts h0 ψ T
  rw [min_eq_right hT, ← sum_subset hM.1 fun t ht n => by
    obtain ⟨x, y⟩ := hM.2 t (Nat.lt_succ_iff.1 (mem_range.1 ht)) n
    cases t with
    | zero => simp [g, x]
    | succ t => simp [g, x, y t rfl]] at e
  have sub : (∑ t ∈ M, ‖g V P X φ t‖^2) / pg / c ≤ (∑ t ∈ range (T0+1), ‖g V P X φ t‖^2) / pg / c := by
    gcongr; exact hM.1
  have a := sum_le_sum (s := range T) fun t _ => (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
    (two (ψ (t+1) - ψ t) (w' T0 V P X φ t) (c := c * (0.499/2)) (by positivity))
  have b := sum_le_sum (s := M) fun t _ => (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
    (two (P' t (ψ t)) (g V P X φ t) (c := c * pg) (by positivity))
  have gP : ∀ t, ⟪P' t (ψ t), g V P X φ t⟫ = ⟪ψ t, g V P X φ t⟫ := fun t => by
    rw [(h.hP' t).sym]; cases t <;> rw [g, h.P'V]
  have d := (mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two).trans
    (two (ψ T - Pi (ψ T)) (w' T0 V P X φ T) (c := c * 0.499) (by positivity))
  rw [inner_sub_left, h.hPi.sym, u] at d
  simp only [gP, sum_add_distrib, ← mul_sum, ← sum_div] at a b
  rw [sum_range_succ _ T, H]
  have n : 0 ≤ ‖w' T0 V P X φ T‖^2 / c := by positivity
  rw [← div_div] at a d; rw [mul_comm c pg, ← div_div] at b
  rw [add_div, mul_div_assoc, add_div]
  generalize (∑ t ∈ range T, ‖w' T0 V P X φ t‖^2) / c = A at *; generalize ‖w' T0 V P X φ T‖^2 / c = B at *
  rw [show A / (0.499/2) = 2000/499 * A by ring] at a; rw [show B / 0.499 = 1000/499 * B by ring] at d
  rw [show (2:ℝ)/0.499 = 2000/499 by norm_num]; nlinarith
theorem toJ (ψ : ℕ → E) (u : E) (n : ℕ) : ∑ t ∈ range (n+1), ⟪ψ t, u⟫ =
    (n+1) * ⟪ψ n, u⟫ - ∑ s ∈ range n, ⟪ψ (s+1) - ψ s, ((s:ℝ)+1) • u⟫ := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ, inner_smul_right, inner_sub_left]; push_cast; ring
theorem cube (n : ℕ) : ∑ s ∈ range n, ((s:ℝ)+1)^2 ≤ ((n:ℝ)+1)^3/3 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ]; push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
theorem summin (q : ℝ) (q0 : 0 ≤ q) (n : ℕ) : ∑ t ∈ range n, min (t:ℝ) q ≤ n * min (n:ℝ) q - (min (n:ℝ) q)^2/2 := by
  induction n with
  | zero => simp [q0]
  | succ n ih =>
    rw [sum_range_succ]; push_cast
    rcases le_total (n:ℝ) q with a | a <;> rcases le_total ((n:ℝ)+1) q with b | b <;>
      simp only [min_eq_left, min_eq_right, a, b] at ih ⊢ <;> nlinarith
theorem Block.pot (h : Block T0 v V Pi P P' X) (hM : Marks T0 M X) (hT : T0 ≤ T) {φ : E} (h0 : P 0 φ = φ) (ψ : ℕ → E) {pg l : ℝ} (p0 : 0 < pg) (l0 : 0 < l) (l1 : l < 1) :
    2 * ip T ψ (J T (Pi φ)) - H M T pg Pi P' ψ ≤ (T+1) / l *
      (2/0.499 * ∑ t ∈ range (T+1), ‖w' T0 V P X φ t‖^2 + (∑ t ∈ range (T0+1), ‖g V P X φ t‖^2) / pg)
      + (T+1)^2 * 1.16^2 / (1-l) * ‖Pi φ‖^2 := by
  have τ0 : 0 < √(T+1:ℝ) := by positivity
  have τ2 : (T+1:ℝ) = √(T+1:ℝ)^2 := (sq_sqrt (by positivity)).symm
  have m := sub_pos.2 l1
  have e : ip T ψ (J T (Pi φ)) = (∑ t ∈ range (T+1), ⟪ψ t, Pi φ⟫) / √(T+1:ℝ) := by
    simp only [ip, J, inner_smul_right, ← mul_sum]; ring
  have a := h.node hM hT h0 ψ p0 (c := l / √(T+1:ℝ)) (by positivity)
  have b := sum_le_sum (s := range T) fun s _ => (mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two).trans
    (two (ψ (s+1) - ψ s) (((s:ℝ)+1) • Pi φ) (c := (1-l) * √(T+1:ℝ) * (0.499/2)) (by positivity))
  simp only [norm_smul, mul_pow, norm_eq_abs, sq_abs, sum_add_distrib, ← mul_sum, ← sum_div, ← sum_mul, sum_neg_distrib] at b
  have k : 0.499/2 * ∑ t ∈ range T, ‖ψ (t+1) - ψ t‖^2 ≤ H M T pg Pi P' ψ := by
    rw [H, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have c := cube T
  rw [e, toJ]
  have N0 := sq_nonneg ‖Pi φ‖
  generalize √(T+1:ℝ) = τ at *; rw [τ2] at c ⊢
  generalize (2/0.499 * ∑ t ∈ range (T+1), ‖w' T0 V P X φ t‖^2 + (∑ t ∈ range (T0+1), ‖g V P X φ t‖^2) / pg) = R at *
  generalize H M T pg Pi P' ψ = h at *; generalize ‖Pi φ‖^2 = N at *
  have a' : 2 * (τ * ⟪ψ T, Pi φ⟫) ≤ l * h + τ^2 / l * R := by
    have := mul_le_mul_of_nonneg_left a τ0.le
    convert this using 1 <;> field_simp
  have c' : (∑ s ∈ range T, ((s:ℝ)+1)^2) * N / ((1-l) * τ * (0.499/2)) ≤ τ * ((τ^2)^2 * 1.16^2 / (1-l) * N) := by
    rw [div_le_iff₀ (by positivity), show τ * ((τ^2)^2 * 1.16^2 / (1-l) * N) * ((1-l) * τ * (0.499/2)) = (τ^2)^3 * (1.16^2 * (0.499/2)) * N by field_simp]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos (pow_pos τ0 2) 3]) N0
  rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ τ0]
  nlinarith [mul_le_mul_of_nonneg_left a' τ0.le, mul_le_mul_of_nonneg_left k (mul_pos m τ0).le]
end RealClock
namespace RealClock
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem mink {ι : Type*} (s : Finset ι) (a b : ι → E) {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hA : ∑ i ∈ s, ‖a i‖^2 ≤ A^2) (hB : ∑ i ∈ s, ‖b i‖^2 ≤ B^2) : ∑ i ∈ s, ‖a i + b i‖^2 ≤ (A+B)^2 := by
  have c := sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
  have d : ∑ i ∈ s, ‖a i‖ * ‖b i‖ ≤ A * B := abs_le_of_sq_le_sq' (c.trans (by
    rw [mul_pow]; exact mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))) (mul_nonneg A0 B0) |>.2
  have e : ∑ i ∈ s, ‖a i + b i‖^2 ≤ ∑ i ∈ s, (‖a i‖^2 + 2 * (‖a i‖ * ‖b i‖) + ‖b i‖^2) := sum_le_sum fun i _ => by
    rw [norm_add_sq_real]; linarith [real_inner_le_norm (a i) (b i)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at e; nlinarith
noncomputable def QQ (T : ℕ) (q r v : ℝ) : ℝ := (√(min 1 (2 * √v) * (q - q^2 / (2 * (T+1)))) + √(r * v))^2
noncomputable def k0 (T : ℕ) (q r v : ℝ) : ℝ := (2*q + r) * v / ((T+1) * QQ T q r v)
noncomputable def pg (T : ℕ) (q r v : ℝ) : ℝ := 2 * 0.499 * (2*q + r) * v / ((T+1) * QQ T q r v)
noncomputable def Phi0 (T : ℕ) (q r v b : ℝ) : ℝ := (T+1)^2 * (√(5.02 * QQ T q r v / b) + 1.16 * √r)^2
variable {T0 T : ℕ} {M : Finset ℕ} {q r v b : ℝ}
theorem half (q0 : 0 ≤ q) (qT : q ≤ T) : q/2 ≤ q - q^2 / (2 * (T+1)) := by
  have : q^2 / (2 * (T+1)) ≤ q/2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith
theorem Qlo (q0 : 0 ≤ q) (qT : q ≤ T) (r1 : 1 ≤ r) (v0 : 0 < v) (v1 : v ≤ 1) : v * (q/2 + r) ≤ QQ T q r v := by
  have h := half q0 qT
  have m : v ≤ min 1 (2 * √v) := le_min v1 (by
    have := sq_sqrt v0.le; have := sqrt_le_one.2 v1; have := sqrt_nonneg v; nlinarith)
  have a := sq_sqrt (show 0 ≤ min 1 (2 * √v) * (q - q^2 / (2 * (T+1))) from mul_nonneg (by linarith) (by linarith))
  have c := sq_sqrt (show 0 ≤ r * v by positivity)
  have d := mul_le_mul m h (by linarith) (by linarith)
  unfold QQ; rw [add_sq, a, c]
  nlinarith [mul_nonneg (sqrt_nonneg (min 1 (2 * √v) * (q - q^2 / (2 * (T+1))))) (sqrt_nonneg (r*v))]
theorem pg_le (q0 : 0 ≤ q) (qT : q ≤ T) (r1 : 1 ≤ r) (v0 : 0 < v) (v1 : v ≤ 1) :
    0 < pg T q r v ∧ pg T q r v ≤ 4 / (T+1) := by
  have h := Qlo q0 qT r1 v0 v1
  have Q0 : 0 < QQ T q r v := lt_of_lt_of_le (by positivity) h
  unfold pg; refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0:ℝ) < T+1 := by positivity
  have : 2 * 0.499 * (2*q + r) * v ≤ 4 * QQ T q r v := by nlinarith [mul_nonneg v0.le q0, mul_pos v0 (show 0 < r by linarith)]
  nlinarith
theorem ip_self (ψ : ℕ → E) : ip T ψ ψ = ∑ t ∈ range (T+1), ‖ψ t‖^2 := by simp [ip]
/-- H ≤ .999 -/
theorem H_le {Pi : E →ₗ[ℝ] E} {P' : ℕ → E →ₗ[ℝ] E} (hPi : Proj Pi) (hP : ∀ t, Proj (P' t)) (hT : M ⊆ range (T+1)) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 0.001)
    (ψ : ℕ → E) : H M T p Pi P' ψ ≤ 0.999 * ip T ψ ψ := by
  have a : ∑ t ∈ range T, ‖ψ (t+1) - ψ t‖^2 ≤ ∑ t ∈ range T, (2 * ‖ψ (t+1)‖^2 + 2 * ‖ψ t‖^2) := sum_le_sum fun t _ => by
    rw [norm_sub_sq_real]; nlinarith [abs_le.1 (abs_real_inner_le_norm (ψ (t+1)) (ψ t)), sq_nonneg (‖ψ (t+1)‖ - ‖ψ t‖)]
  have c : ∑ t ∈ M, ‖P' t (ψ t)‖^2 ≤ ∑ t ∈ range (T+1), ‖ψ t‖^2 :=
    (sum_le_sum fun t _ => (hP t).le _).trans (sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => sq_nonneg _)
  have d := mul_le_mul p1 c (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have e := sum_range_succ (fun t => ‖ψ t‖^2) T; have f := sum_range_succ' (fun t => ‖ψ t‖^2) T
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at a
  rw [ip_self, H, hPi.pyth]; nlinarith [sq_nonneg ‖ψ 0‖, sq_nonneg ‖Pi (ψ T)‖]
theorem ratio {Pi : E →ₗ[ℝ] E} {P' : ℕ → E →ₗ[ℝ] E} {p R : ℝ} (χ : ℕ → E) (h : ∀ ψ, 2 * ip T ψ χ - H M T p Pi P' ψ ≤ R) (ψ) :
    ip T ψ χ^2 ≤ R * H M T p Pi P' ψ := by
  have := discrim_le_zero (a := H M T p Pi P' ψ) (b := -2 * ip T ψ χ) (c := R) fun x => by
    have k := h fun t => x • ψ t
    simp only [ip, H, inner_smul_left, map_smul, ← smul_sub, norm_smul, mul_pow, norm_eq_abs, sq_abs, ← mul_sum, conj_trivial] at k ⊢
    nlinarith
  unfold discrim at this; nlinarith
/-- The adversary: i ranges over (key, block), φ i = sqrt(Pr key) × final state. One query per step, q in expectation, r named blocks. -/
structure Adv {ι : Type*} [Fintype ι] (T0 T : ℕ) (M : Finset ℕ) (q r v b : ℝ) (V Pi : ι → E →ₗ[ℝ] E) (P P' X : ι → ℕ → E →ₗ[ℝ] E) (φ : ι → E) : Prop where
  blk : ∀ i, Block T0 v (V i) (Pi i) (P i) (P' i) (X i)
  mk' : ∀ i, Marks T0 M (X i)
  init : ∀ i, P i 0 (φ i) = φ i
  hT : T0 ≤ T
  q0 : 0 ≤ q
  qT : q ≤ T
  r1 : 1 ≤ r
  v0 : 0 < v
  v1 : v ≤ 1
  b0 : 0 < b
  one : ∀ t < T0, ∑ i, ‖X i t (φ i)‖^2 ≤ 1
  hq : ∑ t ∈ range T0, ∑ i, ‖X i t (φ i)‖^2 ≤ q
  out : ∑ i, ‖X i T0 (φ i)‖^2 ≤ r
  hb : ∑ i, ‖Pi i (φ i)‖^2 ≤ r * b
variable {ι : Type*} [Fintype ι] {V Pi : ι → E →ₗ[ℝ] E} {P P' X : ι → ℕ → E →ₗ[ℝ] E} {φ : ι → E}
theorem Adv.wsum (h : Adv T0 T M q r v b V Pi P P' X φ) :
    ∑ i, ∑ t ∈ range (T+1), ‖w' T0 (V i) (P i) (X i) (φ i) t‖^2 ≤ (T+1) * QQ T q r v := by
  have hh := half h.q0 h.qT; have q0 := h.q0; have r1 := h.r1; have v0 := h.v0
  have m0 : 0 ≤ min 1 (2 * √v) := by positivity
  have τ2 : √(T+1:ℝ)^2 = T+1 := sq_sqrt (by positivity)
  have k := mink (univ ×ˢ range (T+1)) (fun x : ι × ℕ => V x.1 (φ x.1 - P x.1 (min x.2 T0) (φ x.1)))
    (fun x => V x.1 (P x.1 (min x.2 T0) (X x.1 (min x.2 T0) (φ x.1))))
    (A := √(T+1:ℝ) * √(min 1 (2 * √v) * (q - q^2 / (2 * (T+1))))) (B := √(T+1:ℝ) * √(r*v)) (by positivity) (by positivity) ?_ ?_
  · rw [sum_product, ← mul_add, mul_pow, τ2] at k; exact k
  · rw [mul_pow, τ2, sq_sqrt (mul_nonneg m0 (by linarith)), sum_product_right]
    have s := summin q q0 (T+1)
    rw [min_eq_right (by push_cast; linarith [h.qT])] at s; push_cast at s
    have e : (T+1:ℝ) * (min 1 (2 * √v) * (q - q^2 / (2 * (T+1)))) = min 1 (2 * √v) * ((T+1) * q - q^2/2) := by field_simp
    rw [e]; refine le_trans ?_ (mul_le_mul_of_nonneg_left s m0)
    rw [mul_sum]; refine sum_le_sum fun t _ => ?_
    refine (sum_le_sum fun i _ => (h.blk i).mass (h.init i) _ (min_le_right t T0)).trans ?_
    rw [← mul_sum, sum_comm]; refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) m0
    · refine (sum_le_card_nsmul _ _ 1 fun s hs => h.one s (lt_of_lt_of_le (mem_range.1 hs) (min_le_right _ _))).trans ?_
      simp
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right _ _)) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans h.hq
  · rw [mul_pow, τ2, sq_sqrt (by positivity), sum_product_right]
    refine (sum_le_card_nsmul _ _ (r*v) fun t _ => ?_).trans (by simp)
    refine (sum_le_sum fun i _ => (h.blk i).vp _ _).trans ?_
    rw [← mul_sum, mul_comm r]; refine mul_le_mul_of_nonneg_left ?_ v0.le
    dsimp only
    rcases lt_or_ge t T0 with c | c
    · rw [min_eq_left c.le]; exact (h.one t c).trans r1
    · rw [min_eq_right c]; exact h.out
/-- Potentials R i ≥ sup ⟨ψ|J Pi φ⟩²/⟨H⟩ with Σ R ≤ Φ_0 b. -/
theorem Adv.clock_potential_bound (h : Adv T0 T M q r v b V Pi P P' X φ) : ∃ R : ι → ℝ, (∀ i, 0 ≤ R i) ∧ ∑ i, R i ≤ Phi0 T q r v b * b ∧
    ∀ i ψ, ip T ψ (J T (Pi i (φ i)))^2 ≤ R i * H M T (pg T q r v) (Pi i) (P' i) ψ := by
  have q0 := h.q0; have r1 := h.r1; have v0 := h.v0; have b0 := h.b0; have r0 : 0 < r := by linarith
  have Q0 : 0 < QQ T q r v := lt_of_lt_of_le (by positivity) (Qlo q0 h.qT r1 v0 h.v1)
  have p0 := (pg_le q0 h.qT r1 v0 h.v1).1
  have A0 : 0 < √(5.02 * QQ T q r v / b) := by positivity
  have B0 : 0 < 1.16 * √r := by positivity
  have A2 : √(5.02 * QQ T q r v / b)^2 * b = 5.02 * QQ T q r v := by rw [sq_sqrt (by positivity)]; field_simp
  have B2 : (1.16 * √r)^2 = 1.16^2 * r := by rw [mul_pow, sq_sqrt r0.le]
  unfold Phi0
  generalize √(5.02 * QQ T q r v / b) = A at *; generalize 1.16 * √r = B at *
  have l1 : A / (A+B) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have l2 := sub_pos.2 l1
  refine ⟨_, fun i => ?_, ?_, fun i => ratio _ fun ψ => (h.blk i).pot (h.mk' i) h.hT (h.init i) ψ p0 (l := A/(A+B)) (by positivity) l1⟩
  · positivity
  have g1 : ∑ i, ∑ t ∈ range (T0+1), ‖g (V i) (P i) (X i) (φ i) t‖^2 ≤ v * (2*q + r) := by
    refine (sum_le_sum fun i _ => (h.blk i).src (φ i) T0 le_rfl).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [h.hq, h.out]) v0.le
  have g2 : v * (2*q + r) / pg T q r v = (T+1) * QQ T q r v * (500/499) := by unfold pg; field_simp; norm_num
  have g3 := (div_le_div_of_nonneg_right g1 p0.le).trans_eq g2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div, show (2:ℝ)/0.499 = 2000/499 by norm_num]
  have w := h.wsum
  have t0 : (0:ℝ) < T+1 := by positivity
  have x1 := mul_le_mul_of_nonneg_left (show 2000/499 * ∑ i, ∑ t ∈ range (T+1), ‖w' T0 (V i) (P i) (X i) (φ i) t‖^2 +
    (∑ i, ∑ t ∈ range (T0+1), ‖g (V i) (P i) (X i) (φ i) t‖^2) / pg T q r v ≤ (T+1) * (A^2 * b) by
      rw [A2]; nlinarith [mul_pos t0 Q0]) (show 0 ≤ (T+1:ℝ) / (A/(A+B)) by positivity)
  have x2 := mul_le_mul_of_nonneg_left h.hb (show 0 ≤ (T+1:ℝ)^2 * 1.16^2 / (1 - A/(A+B)) by positivity)
  refine (add_le_add x1 x2).trans_eq ?_
  rw [show 1 - A/(A+B) = B/(A+B) by field_simp; ring,
    show (T+1:ℝ)^2 * 1.16^2 / (B/(A+B)) * (r*b) = (T+1)^2 / (B/(A+B)) * (1.16^2 * r) * b by ring, ← B2]
  field_simp
/-- On a vector u ∈ im Pi with |P'u|² ≤ e|u|² at every mark. -/
theorem marked_form_bound {Pi : E →ₗ[ℝ] E} {P' : ℕ → E →ₗ[ℝ] E} (q0 : 0 ≤ q) (r0 : 0 ≤ r) (v0 : 0 ≤ v) {e : ℝ} (e0 : 0 ≤ e) (u : E)
    (hu : Pi u = u) (he : ∀ t ∈ M, ‖P' t u‖^2 ≤ e * ‖u‖^2) :
    H M T (pg T q r v) Pi P' (J T u) ≤ k0 T q r v * (#M / (T+1)) * e * ‖u‖^2 := by
  have s := sum_le_card_nsmul M _ _ he
  have k : 0 ≤ k0 T q r v := by unfold k0 QQ; positivity
  have p : pg T q r v = 0.998 * k0 T q r v := by unfold pg k0; ring
  simp only [H, J, sub_self, norm_zero, map_smul, hu, norm_smul, mul_pow, norm_eq_abs, sq_abs, ← mul_sum, div_pow,
    sq_sqrt (show (0:ℝ) ≤ T+1 by positivity)]
  simp only [nsmul_eq_mul] at s
  have n : 0 ≤ #M / (T+1:ℝ) * (e * ‖u‖^2) := by positivity
  have : 1^2 / (T+1:ℝ) * ∑ t ∈ M, ‖P' t u‖^2 ≤ #M / (T+1:ℝ) * (e * ‖u‖^2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_pow, one_mul]; gcongr
  have z := mul_le_mul_of_nonneg_left this k
  rw [p]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]; nlinarith [mul_nonneg k n]
/-- eigen-decomposition of a form h on lists, eigenvalues sin²θ -/
structure Spec {κ : Type*} [Fintype κ] [DecidableEq κ] (T : ℕ) (h : (ℕ → E) → ℝ) (ε : κ → ℕ → E) (θ : κ → ℝ) : Prop where
  orth : ∀ k l, ip T (ε k) (ε l) = if k = l then 1 else 0
  full : ∀ ψ, ip T ψ ψ = ∑ k, ip T (ε k) ψ^2
  diag : ∀ ψ, h ψ = ∑ k, sin (θ k)^2 * ip T (ε k) ψ^2
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- ⟨u|J⁺ a_L(H) J|u⟩ -/
noncomputable def test (T L : ℕ) (ε : κ → ℕ → E) (θ : κ → ℝ) (u : E) : ℝ := ∑ k, Short.a L (θ k) * ip T (ε k) (J T u)^2
theorem ipJ (u : E) : ip T (J T u) (J T u) = ‖u‖^2 := by
  rw [ip_self]; simp only [J, norm_smul, mul_pow, norm_eq_abs, sq_abs, div_pow, sq_sqrt (show (0:ℝ) ≤ T+1 by positivity)]
  simp; field_simp
theorem Spec.val {h : (ℕ → E) → ℝ} {ε : κ → ℕ → E} {θ} (s : Spec T h ε θ) (k) : h (ε k) = sin (θ k)^2 := by
  rw [s.diag]; simp [s.orth]
theorem Spec.pot {h : (ℕ → E) → ℝ} {ε : κ → ℕ → E} {θ} (s : Spec T h ε θ) {R : ℝ} (R0 : 0 ≤ R) (χ) (hR : ∀ ψ, ip T ψ χ^2 ≤ R * h ψ) :
    (∀ k, sin (θ k)^2 = 0 → ip T (ε k) χ^2 = 0) ∧ ∑ k, 1 / sin (θ k)^2 * ip T (ε k) χ^2 ≤ R := by
  refine ⟨fun k z => le_antisymm (by simpa [s.val, z] using hR (ε k)) (sq_nonneg _), ?_⟩
  have lin : ∀ (c : κ → ℝ) (χ), ip T (fun t => ∑ k, c k • ε k t) χ = ∑ k, c k * ip T (ε k) χ := fun c χ => by
    simp only [ip, sum_inner, inner_smul_left, conj_trivial, mul_sum]; exact sum_comm
  have sy : ∀ ψ χ : ℕ → E, ip T ψ χ = ip T χ ψ := fun ψ χ => sum_congr rfl fun _ _ => real_inner_comm _ _
  have k := hR fun t => ∑ k, (ip T (ε k) χ / sin (θ k)^2) • ε k t
  rw [s.diag, lin] at k
  simp only [sy (ε _) (fun t => ∑ k, (ip T (ε k) χ / sin (θ k)^2) • ε k t), lin, s.orth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at k
  rw [sum_congr rfl (g := fun k => 1 / sin (θ k)^2 * ip T (ε k) χ^2) fun k _ => by ring,
    sum_congr rfl (f := fun k => sin (θ k)^2 * _) (g := fun k => 1 / sin (θ k)^2 * ip T (ε k) χ^2) fun k _ => by
      by_cases z : sin (θ k) = 0
      · simp [z]
      · field_simp] at k
  by_contra c; push Not at c; nlinarith
/-- **r = 1**: acceptance of the short test without the measurement of the message, minus acceptance with that measurement. -/
theorem Adv.short_test_accept {μ : Type*} [Fintype μ] (h : Adv T0 T M q 1 v b V Pi P P' X φ) (T4 : 4000 ≤ T) (hb : b = ∑ i, ‖Pi i (φ i)‖^2)
    (ε : ι → κ → ℕ → E) (θ : ι → κ → ℝ) (s : ∀ i, Spec T (H M T (pg T q 1 v) (Pi i) (P' i)) (ε i) (θ i))
    (L : ℕ) (hL : 2 ≤ L) (Q : ι → μ → E →ₗ[ℝ] E) (e : ℝ) (e0 : 0 ≤ e) (hQ : ∀ i x, ∑ m, ‖Q i m x‖^2 ≤ ‖x‖^2)
    (QPi : ∀ i m x, Pi i (Q i m x) = Q i m (Pi i x))
    (bad : ∀ i m x, ∀ t ∈ M, ‖P' i t (Q i m (Pi i x))‖^2 ≤ e * ‖Q i m (Pi i x)‖^2) :
    b * (max (Short.vt L / (Short.vt L + (Phi0 T q 1 v b + 1000))) (1 - (Phi0 T q 1 v b + 1000) / (4 * L^2)) - Short.vt L * (k0 T q 1 v * (#M / (T+1))) * e) ≤
      ∑ i, test T L (ε i) (θ i) (Pi i (φ i)) - ∑ i, ∑ m, test T L (ε i) (θ i) (Q i m (Pi i (φ i))) := by
  obtain ⟨R, R0, RS, hR⟩ := h.clock_potential_bound
  obtain ⟨p0, p1⟩ := pg_le h.q0 h.qT h.r1 h.v0 h.v1
  have t4 : (4000:ℝ) ≤ T := by exact_mod_cast T4
  have l2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have vt0 : 0 < Short.vt L := by unfold Short.vt; nlinarith
  have b0 := h.b0
  have F0 : 0 ≤ Phi0 T q 1 v b := by unfold Phi0; positivity
  have lam : ∀ i k, sin (θ i k)^2 ≤ 0.999 := fun i k => by
    have := H_le (h.blk i).hPi (h.blk i).hP' ((h.mk' i).1.trans (range_mono (Nat.succ_le_succ h.hT))) p0.le (p1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)) (ε i k)
    rwa [(s i).val, (s i).orth, if_pos rfl, mul_one] at this
  have pt := fun i => (s i).pot (R0 i) _ (hR i)
  have pS := (sum_le_sum (s := univ) fun i _ => (pt i).2).trans RS
  have bS : b = ∑ i, ∑ k, ip T (ε i k) (J T (Pi i (φ i)))^2 := by
    rw [hb]; exact sum_congr rfl fun i _ => by rw [← (s i).full, ipJ]
  rw [mul_sub]; refine sub_le_sub ?_ ?_
  · unfold test
    have pz := fun i => (pt i).1
    have c0 : ∀ i k, 0 ≤ ip T (ε i k) (J T (Pi i (φ i)))^2 := fun _ _ => sq_nonneg _
    generalize Phi0 T q 1 v b = Φ at *
    have gen : ∀ α β : ℝ, 0 ≤ β → (∀ i k, 0 < sin (θ i k)^2 → α - β * (1 / sin (θ i k)^2) ≤ Short.a L (θ i k)) →
        b * (α - β * Φ) ≤ ∑ i, ∑ k, Short.a L (θ i k) * ip T (ε i k) (J T (Pi i (φ i)))^2 := fun α β β0 g => by
      have : ∑ i, ∑ k, (α * ip T (ε i k) (J T (Pi i (φ i)))^2 - β * (1 / sin (θ i k)^2 * ip T (ε i k) (J T (Pi i (φ i)))^2)) ≤ _ :=
        sum_le_sum fun i _ => sum_le_sum (g := fun k => Short.a L (θ i k) * ip T (ε i k) (J T (Pi i (φ i)))^2) fun k _ => by
          rcases (sq_nonneg (sin (θ i k))).eq_or_lt with z | z
          · simp [pz i k z.symm]
          · nlinarith [mul_le_mul_of_nonneg_right (g i k z) (c0 i k)]
      simp only [sum_sub_distrib, ← mul_sum] at this; rw [← bS] at this
      nlinarith [mul_le_mul_of_nonneg_left pS β0]
    rw [mul_max_of_nonneg _ _ b0.le]; refine max_le ?_ ?_
    · set a := Short.vt L / (Short.vt L + (Φ + 1000)) with ha
      refine le_trans (le_of_eq ?_) (gen (2*a - a^2 * (1 + 1000 / Short.vt L)) (a^2 / Short.vt L) (by positivity) fun i k z => ?_)
      · rw [ha]; field_simp; ring
      obtain ⟨x, y⟩ := Short.second L hL _ z (lam i k)
      have w : 2*a - a^2 * (1 / Short.a L (θ i k)) ≤ Short.a L (θ i k) := by
        have : a^2 * (1 / Short.a L (θ i k)) - 2*a + Short.a L (θ i k) = (a - Short.a L (θ i k))^2 / Short.a L (θ i k) := by field_simp; ring
        have : 0 ≤ (a - Short.a L (θ i k))^2 / Short.a L (θ i k) := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left y (sq_nonneg a)
      refine le_trans (le_of_eq_of_le (b := 2*a - a^2 * (1 + (1 / sin (θ i k)^2 + 1000) / Short.vt L)) (by ring) (by linarith)) w
    · refine le_trans (le_of_eq ?_) (gen (1 - 1000 / (4 * L^2)) (1 / (4 * L^2)) (by positivity) fun i k z => ?_)
      · ring
      have := Short.tail_form L (by omega) _ z (lam i k)
      refine le_of_eq_of_le (b := 1 - (1 / sin (θ i k)^2 + 1000) / (4 * L^2)) (by ring) (by linarith)
  · have k : 0 ≤ k0 T q 1 v := by have := h.q0; have := h.v0; unfold k0 QQ; positivity
    rw [hb, sum_mul]; refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hQ i _) (by positivity))
    rw [sum_mul]; refine sum_le_sum fun m _ => ?_
    have c := marked_form_bound (T := T) (P' := P' i) h.q0 zero_le_one h.v0.le e0 (Q i m (Pi i (φ i)))
      (by rw [QPi, (h.blk i).hPi.idem]) (bad i m _)
    rw [(s i).diag] at c
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left c vt0.le).trans_eq (by ring))
    rw [mul_sum]; refine sum_le_sum fun k _ => ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (Short.first L (by omega) _ (lam i k)) (sq_nonneg _)
end RealClock
namespace RealClock
open scoped RealInnerProductSpace
section ex
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def Rep (h : W → ℝ) : Prop := ∃ A : W →ₗ[ℝ] W, A.IsSymmetric ∧ ∀ x, h x = ⟪x, A x⟫
theorem Rep.add {h k : W → ℝ} : Rep h → Rep k → Rep fun x => h x + k x
  | ⟨A, a, b⟩, ⟨B, c, d⟩ => ⟨A + B, a.add c, fun x => by simp [b, d, inner_add_right]⟩
theorem Rep.mul {h : W → ℝ} (c : ℝ) : Rep h → Rep fun x => c * h x
  | ⟨A, a, b⟩ => ⟨c • A, a.smul (by simp), fun x => by simp [b, inner_smul_right]⟩
theorem Rep.sum (s : Finset ℕ) (h : ℕ → W → ℝ) (r : ∀ t, Rep (h t)) : Rep fun x => ∑ t ∈ s, h t x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, LinearMap.IsSymmetric.zero, by simp⟩
  | insert a s n ih => simp only [sum_insert n]; exact (r a).add ih
theorem Rep.sq (L : W →ₗ[ℝ] E) : Rep fun x => ‖L x‖^2 :=
  ⟨L.adjoint ∘ₗ L, fun x y => by simp [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right],
    fun x => by simp [LinearMap.adjoint_inner_right]⟩
/-- the eigen-decomposition exists (finite dimension) -/
theorem spec_ex {M : Finset ℕ} {T : ℕ} {Pi : E →ₗ[ℝ] E} {P' : ℕ → E →ₗ[ℝ] E} (hPi : Proj Pi) (hP : ∀ t, Proj (P' t)) (hT : M ⊆ range (T+1)) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 0.001) :
    ∃ (ε : Fin ((T+1) * Module.finrank ℝ E) → ℕ → E) (θ : _), Spec T (H M T p Pi P') ε θ := by
  let W := PiLp 2 fun _ : Fin (T+1) => E
  let pj : ℕ → W →ₗ[ℝ] E := fun t => PiLp.projₗ 2 (fun _ : Fin (T+1) => E) (Fin.ofNat (T+1) t)
  let ρ : (ℕ → E) → W := fun ψ => WithLp.toLp 2 fun i => ψ i
  have pr : ∀ ψ, ∀ t < T+1, pj t (ρ ψ) = ψ t := fun ψ t ht => by simp [pj, ρ, Fin.ofNat, Nat.mod_eq_of_lt ht]; rfl
  have rp : ∀ x, ρ (fun t => pj t x) = x := fun x => by ext i; simp [pj, ρ]; rfl
  have iρ : ∀ ψ χ, ip T ψ χ = ⟪ρ ψ, ρ χ⟫ := fun ψ χ => by rw [ip, sum_range, PiLp.inner_apply]
  obtain ⟨A, a, hA⟩ : Rep fun x : W => H M T p Pi P' fun t => pj t x :=
    (((Rep.sum (range T) _ fun t => Rep.sq (pj (t+1) - pj t)).mul _).add ((Rep.sq (pj T - Pi ∘ₗ pj T)).mul _)).add
      ((Rep.sum M _ fun t => Rep.sq (P' t ∘ₗ pj t)).mul _)
  have hρ : ∀ ψ, H M T p Pi P' ψ = ⟪ρ ψ, A (ρ ψ)⟫ := fun ψ => by
    rw [← hA]; unfold H; dsimp only; rw [pr ψ T (by omega)]; congr 2
    · congr 1; exact sum_congr rfl fun t ht => by have := mem_range.1 ht; rw [pr _ _ (by omega), pr _ _ (by omega)]
    · exact sum_congr rfl fun t ht => by rw [pr _ _ (mem_range.1 (hT ht))]
  have n : Module.finrank ℝ W = (T+1) * Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin (T+1) → E)).finrank_eq, Module.finrank_pi_fintype]; simp
  have ev := a.apply_eigenvectorBasis n
  generalize a.eigenvectorBasis n = b at ev; generalize a.eigenvalues n = l at ev
  have val : ∀ k, H M T p Pi P' (fun t => pj t (b k)) = l k := fun k => by rw [hρ, rp, ev, inner_smul_right]; simp
  have l0 : ∀ k, 0 ≤ l k := fun k => by rw [← val]; unfold H; positivity
  have l1 : ∀ k, l k ≤ 1 := fun k => by
    have := H_le hPi hP hT p0 p1 fun t => pj t (b k)
    rw [val, iρ, rp] at this; simp at this; linarith
  refine ⟨fun k t => pj t (b k), fun k => arcsin √(l k), fun k j => ?_, fun ψ => ?_, fun ψ => ?_⟩
  · rw [iρ, rp, rp]; exact orthonormal_iff_ite.1 b.orthonormal k j
  · simp only [iρ, rp]; rw [← b.sum_inner_mul_inner]; exact sum_congr rfl fun k _ => by rw [real_inner_comm, sq]
  · simp only [iρ, rp]; rw [hρ, ← b.sum_inner_mul_inner]; refine sum_congr rfl fun k _ => ?_
    rw [sin_arcsin (by linarith [sqrt_nonneg (l k)]) (sqrt_le_one.2 (l1 k)), sq_sqrt (l0 k), ← a, ev, inner_smul_left, real_inner_comm]
    simp; ring
end ex
end RealClock
#print axioms RealClock.Adv.clock_potential_bound
#print axioms RealClock.marked_form_bound
#print axioms RealClock.H_le
#print axioms RealClock.pg_le
#print axioms RealClock.Adv.short_test_accept
#print axioms RealClock.spec_ex
