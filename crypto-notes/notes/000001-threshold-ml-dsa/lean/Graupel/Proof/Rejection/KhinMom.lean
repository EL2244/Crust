import Graupel.Proof.Rejection.KhinBase
open Graupel.Rejection.Abstract

open Matrix Finset
open scoped Nat

namespace Mldsa.LawG.Khin

variable {κ : Type} [Fintype κ] [DecidableEq κ] {α : Type} [Fintype α] [DecidableEq α]

theorem pair_le (x y : ℝ) {j l : ℕ} (h : Even (j + l)) :
    x ^ j * y ^ l + x ^ l * y ^ j ≤ x ^ (j + l) + y ^ (j + l) := by
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have h1 : x ^ j * y ^ l ≤ |x| ^ j * |y| ^ l := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
  have h2 : x ^ l * y ^ j ≤ |x| ^ l * |y| ^ j := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]; exact le_abs_self _
  rw [← h.pow_abs x, ← h.pow_abs y, pow_add, pow_add]
  have : 0 ≤ (|x| ^ j - |y| ^ j) * (|x| ^ l - |y| ^ l) := by
    rcases le_total |x| |y| with hxy | hxy
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hx hxy _))
        (sub_nonpos.2 (pow_le_pow_left₀ hx hxy _))
    · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy hxy _))
        (sub_nonneg.2 (pow_le_pow_left₀ hy hxy _))
  nlinarith

theorem sum_mixed_le (x y : ℝ) {n : ℕ} (h : Even n) :
    2 * ∑ j ∈ range (n + 1), x ^ j * y ^ (n - j) ≤ (n + 1) * (x ^ n + y ^ n) := by
  have hr : ∑ j ∈ range (n + 1), x ^ j * y ^ (n - j) = ∑ j ∈ range (n + 1), x ^ (n - j) * y ^ j := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  rw [two_mul]
  nth_rewrite 2 [hr]
  rw [← sum_add_distrib]
  calc _ ≤ ∑ j ∈ range (n + 1), (x ^ n + y ^ n) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j + (n - j) = n := by have := mem_range.1 hj; omega
        have := pair_le x y (j := j) (l := n - j) (by rwa [hj'])
        rwa [hj'] at this
    _ = _ := by simp; ring

theorem gm_am {P M : Matrix κ κ ℝ} (DP : Sp P) (DM : Sp M) (u : κ → ℝ) {n : ℕ} (h : Even n) :
    2 * ∑ j ∈ range (n + 1), (u ⬝ᵥ (P ^ j *ᵥ u)) * (u ⬝ᵥ (M ^ (n - j) *ᵥ u)) ≤
      (n + 1) * (u ⬝ᵥ u) * (u ⬝ᵥ (P ^ n *ᵥ u) + u ⬝ᵥ (M ^ n *ᵥ u)) := by
  simp only [DP.quad, DM.quad]
  have e1 : ∑ j ∈ range (n + 1), (∑ i, DP.co u i ^ 2 * DP.lam i ^ j) *
      (∑ i, DM.co u i ^ 2 * DM.lam i ^ (n - j)) =
      ∑ i, ∑ l, DP.co u i ^ 2 * DM.co u l ^ 2 * ∑ j ∈ range (n + 1), DP.lam i ^ j * DM.lam l ^ (n - j) := by
    simp only [sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  have e2 : (u ⬝ᵥ u) * (∑ i, DP.co u i ^ 2 * DP.lam i ^ n + ∑ i, DM.co u i ^ 2 * DM.lam i ^ n) =
      ∑ i, ∑ l, DP.co u i ^ 2 * DM.co u l ^ 2 * (DP.lam i ^ n + DM.lam l ^ n) := by
    rw [mul_add]
    nth_rewrite 1 [← DM.sum_co u]
    rw [← DP.sum_co u, mul_comm (∑ i, DM.co u i ^ 2), sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun l _ => by ring
  rw [e1, mul_assoc, e2, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun l _ => ?_
  have := mul_le_mul_of_nonneg_left (sum_mixed_le (DP.lam i) (DM.lam l) h)
    (mul_nonneg (sq_nonneg (DP.co u i)) (sq_nonneg (DM.co u l)))
  linarith

noncomputable def spX (u : α → κ → ℝ) (η : α → Bool) : Sp (X u (sign η)) :=
  (exists_sp _ (X_symm u _)).some

noncomputable def mom (u : α → κ → ℝ) (k : ℕ) : ℝ := average fun η => ∑ i, (spX u η).lam i ^ k

theorem mom_step {u : α → κ → ℝ} (hu : Frame u) {μ : ℝ} (hμ : ∀ a, u a ⬝ᵥ u a ≤ μ) {n : ℕ}
    (h : Even n) : mom u (n + 2) ≤ (n + 1) * μ * mom u n := by
  have e1 : mom u (n + 2) =
      ∑ a, average fun η => sign η a * (u a ⬝ᵥ (X u (sign η) ^ (n + 1) *ᵥ u a)) := by
    rw [← avg_sum]; unfold mom; congr 1; funext η
    simp only [(spX u η).quad]
    rw [← tr_mul_eq]
    exact sum_congr rfl fun i _ => by ring
  have e2 : mom u n = ∑ a, average fun η => u a ⬝ᵥ (X u (sign η) ^ n *ᵥ u a) := by
    rw [← avg_sum]; unfold mom; congr 1; funext η
    simp only [(spX u η).quad]
    rw [← tr_eq hu]
  rw [e1, e2, mul_sum]
  refine sum_le_sum fun a _ => avg_sgn_le a _ _ _ fun η => ?_
  have hr := renewal (X u (sign (Function.update η a false))) (u a) 2 (n + 1)
  rw [← X_update] at hr
  have hg := gm_am (spX u (Function.update η a true)) (spX u (Function.update η a false)) (u a) h
  have hpos : 0 ≤ u a ⬝ᵥ (X u (sign (Function.update η a true)) ^ n *ᵥ u a) +
      u a ⬝ᵥ (X u (sign (Function.update η a false)) ^ n *ᵥ u a) := by
    rw [(spX u (Function.update η a true)).quad, (spX u (Function.update η a false)).quad]
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (h.pow_nonneg _))
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (h.pow_nonneg _))
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hμ a) (by positivity : (0 : ℝ) ≤ n + 1)) hpos
  simp only [Nat.add_sub_cancel] at hr
  linarith

theorem mom_le {u : α → κ → ℝ} (hu : Frame u) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ a, u a ⬝ᵥ u a ≤ μ)
    (p : ℕ) : mom u (2 * p) ≤ Fintype.card κ * ((2 * p - 1)‼ : ℝ) * μ ^ p := by
  induction p with
  | zero => simp [mom, avg_const]
  | succ p ih =>
    have h1 := mom_step hu hμ (n := 2 * p) (even_two_mul p)
    have e : (2 * (p + 1) - 1)‼ = (2 * p + 1) * (2 * p - 1)‼ := by
      rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega, Nat.doubleFactorial_add_one]
    rw [show 2 * (p + 1) = 2 * p + 2 by ring] at *
    have h2 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((2 * p : ℕ) + 1) * μ)
    rw [e]; push_cast at *
    calc _ ≤ _ := h1.trans h2
      _ = _ := by ring

theorem khintchine_frame {u : α → κ → ℝ} (hu : Frame u) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ a, u a ⬝ᵥ u a ≤ μ) {p : ℕ} (hp : 1 ≤ p) :
    average (fun η => opn (X u (sign η)) ^ (2 * p)) ≤ Fintype.card κ * ((2 * p - 1)‼ : ℝ) * μ ^ p := by
  refine le_trans (avg_mono fun η => ?_) (mom_le hu hμ0 hμ p)
  refine ((spX u η).opn_pow_le (by omega)).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  exact (even_two_mul p).pow_abs _

end Mldsa.LawG.Khin
