import LargeTables.Proof.Signer.Verdict.Constants
import MoulinTables.Proof.Verdict.Threshold

/-! # The verdict as a threshold on the coin -/
noncomputable section
namespace LargeTables.Signer.Ends
open Common Common.Negacyclic Finset MoulinTables
open MoulinCores (Chal bits)
open MoulinTables.Threshold (dot_product dot_gram ratio_eq)
open scoped ENNReal

/-- The cell against the index, for a number that is the integer T modulo 2^64. -/
theorem passes_iff (D : Long) (T j : ℤ) (U : Fin (2 ^ 20)) (E : ℕ × ℕ) :
    (Kit.mk (D - (T : Long) + 2 ^ 22 * U.val + 2 ^ 42 * E.1) U E).Passes j ↔
      Row.three.At (-((2 ^ 22 * U.val - (2 ^ 57 * j - D.val + T)) / 2 ^ 42)) E := by
  have e : ((D - (T : Long) + 2 ^ 22 * U.val + 2 ^ 42 * E.1).val : ℤ) = (D.val - T + 2 ^ 22 * U.val + 2 ^ 42 * E.1) % 2 ^ 64 := by
    have := ZMod.val_intCast (n := 2 ^ 64) (D.val - T + 2 ^ 22 * U.val + 2 ^ 42 * E.1 : ℤ)
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    rw [← this]; congr 2; push_cast; rw [ZMod.natCast_zmod_val]; norm_num
  simp only [Kit.Passes, Kit.cell, Row.At, Row.cells, Row.k₀]
  generalize (D - (T : Long) + 2 ^ 22 * U.val + 2 ^ 42 * E.1).val = o at e
  generalize D.val = d at e
  omega

/-- The integer of the statistic, against the log-ratio. -/
theorem statistic_off (s x : Pair) {c : Chal} (hν : ShortShift (shift c s)) : ∃ (T : ℤ) (δ : ℝ), statistic s x c = T ∧ 0 ≤ δ ∧ δ ≤ 2.44e-13 ∧
    (T : ℝ) / 2 ^ 64 = δ - logRatio .three (shift c s) x / Row.three.circle := by
  have hθ := ratio_eq .three (shift c s) x
  rw [← dot_product, ← dot_gram] at hθ
  have h1 := hν.1
  have h0 : 0 ≤ ∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← dot_gram] at h0 h1
  refine ⟨_, (∑ i, mul c (conj c) i * gram s i : ℤ) * (2132919163 / 2 ^ 64 - 1 / (2 * 516 * 8380417)), rfl, ?_, ?_, ?_⟩
  · exact mul_nonneg (Int.cast_nonneg h0) (by norm_num)
  · have : ((∑ i, mul c (conj c) i * gram s i : ℤ) : ℝ) ≤ 3140 ^ 2 := by exact_mod_cast h1
    exact (mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)
  · rw [hθ, neg_mul, neg_div, mul_div_cancel_left₀ _ Row.three.circle_pos.ne', gain_eq]
    generalize ∑ i, mul c (conj c) i * gram s i = S
    generalize ∑ i, c i * product x s i = I
    simp only [Row.n, Row.k₁, Row.k₂, q]
    push_cast
    ring

/-- The mean of a value that takes two values, by the count K of the first. -/
theorem mean_two {N K : ℕ} [NeZero N] (hK : K ≤ N) (f : ℝ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (mean (unif (Fin N)) fun U => .ofReal (f (if U.val < K then 1 else 0))) = .ofReal ((K * f 1 + (N - K) * f 0) / N) := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have c : #{U : Fin N | U.val < K} = K := by rw [Fin.card_filter_val_lt, min_eq_right hK]
  have c' : #{U : Fin N | ¬ U.val < K} = N - K := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun U => U.val < K
    rw [c, card_univ, Fintype.card_fin] at this; omega
  rw [mean_unif, Fintype.card_fin, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => hf _, ENNReal.ofReal_div_of_pos N0, ENNReal.ofReal_natCast]
  simp only [apply_ite f]
  rw [sum_ite, sum_const, sum_const, c, c', nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hK]

end LargeTables.Signer.Ends
