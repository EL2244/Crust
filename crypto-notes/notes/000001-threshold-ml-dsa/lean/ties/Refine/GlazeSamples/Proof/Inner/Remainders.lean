import Refine.GlazeSamples.Proof.Inner.Weights
/-! # The integer behind eight scaled residues -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Finset
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem but_eq : ∀ k : Fin 8, but k 8 = others k := by decide +kernel
theorem coprime : ∀ i j : Fin 8, i ≠ j → Nat.Coprime (P i) (P j) := by decide +kernel
theorem all_eq : but 8 8 = ∏ k, P k := by decide +kernel
theorem divides {y : Fin 8 → ℕ} {z : ℤ} (h : ∀ k, (y k : ZMod (P k)) = (scale * 256 * (z : W)) k) : ∃ t : ℤ, ∑ k, (y k : ℤ) * but k 8 = z + but 8 8 * t := by
  have : (∏ k, (P k : ℤ)) ∣ ∑ k, (y k : ℤ) * but k 8 - z := by
    refine prod_dvd_of_coprime (fun i _ j _ ne => Nat.isCoprime_iff_coprime.2 (coprime i j ne)) fun k _ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast
    rw [sum_eq_single k (fun j _ ne => ?_) (by simp), h, but_eq]
    · have := congrFun scale_mul k
      simp only [Pi.mul_apply, Pi.one_apply, Pi.intCast_apply] at this ⊢
      linear_combination (z : ZMod (P k)) * this
    · rw [but_eq, others, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_prod_of_mem _ (mem_erase.2 ⟨ne.symm, mem_univ _⟩)), mul_zero]
  obtain ⟨t, e⟩ := this
  exact ⟨t, by rw [all_eq, Nat.cast_prod, ← e]; ring⟩
theorem each_near : ∀ k : Fin 8, but 8 8 * (2 ^ 58 / P k) ≤ 2 ^ 58 * but k 8 ∧ 2 ^ 58 * but k 8 ≤ but 8 8 * (2 ^ 58 / P k) + but 8 8 := by decide +kernel
theorem all_size : 2 ^ 215 + 2 ^ 214 ≤ but 8 8 := by decide +kernel
/-- The rounded sum of the fractions counts the multiples of the product of all primes. -/
theorem wraps {y : Fin 8 → ℕ} {z t : ℤ} (hy : ∀ k, y k < 2 ^ 28) (hz : |z| < 2 ^ 214) (e : ∑ k, (y k : ℤ) * but k 8 = z + but 8 8 * t) :
    (((∑ k, y k * (2 ^ 58 / P k) + 2 ^ 57) / 2 ^ 58 : ℕ) : ℤ) = t := by
  have lo : but 8 8 * ∑ k, y k * (2 ^ 58 / P k) ≤ 2 ^ 58 * ∑ k, y k * but k 8 := by
    rw [mul_sum, mul_sum]; exact sum_le_sum fun k _ => by have := Nat.mul_le_mul_left (y k) (each_near k).1; linarith
  have hi : 2 ^ 58 * ∑ k, y k * but k 8 ≤ but 8 8 * ∑ k, y k * (2 ^ 58 / P k) + ∑ _k : Fin 8, 2 ^ 28 * but 8 8 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by have := Nat.mul_le_mul_left (y k) (each_near k).2; have := Nat.mul_le_mul_right (but 8 8) (hy k).le; linarith
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hi
  have e' : ((∑ k, y k * but k 8 : ℕ) : ℤ) = z + but 8 8 * t := by push_cast; exact e
  have big := all_size
  generalize ∑ k, y k * but k 8 = A at *
  generalize ∑ k, y k * (2 ^ 58 / P k) = S at *
  generalize but 8 8 = M at *
  zify at lo hi big
  rw [e'] at lo hi
  rw [abs_lt] at hz
  have a : (S : ℤ) < 2 ^ 58 * t + 2 ^ 57 := by
    by_contra c; rw [not_lt] at c
    have := mul_le_mul_of_nonneg_left c (show (0 : ℤ) ≤ M by positivity); nlinarith
  have b : 2 ^ 58 * t - 2 ^ 57 ≤ S := by
    by_contra c; rw [not_le] at c
    have := mul_le_mul_of_nonneg_left c.le (show (0 : ℤ) ≤ M by positivity); nlinarith
  clear * - a b; omega
theorem limb_lt (n j : ℕ) : limb n j < 2 ^ 30 := by unfold limb; split; exacts [Nat.mod_lt _ (by norm_num), by norm_num]
theorem limbs_join {n : ℕ} (h : n < 2 ^ 180) : ∑ j ∈ range 6, limb n j * 2 ^ (30 * j) = n := by
  simp only [sum_range_succ, range_zero, sum_empty, limb]; norm_num; omega
theorem weight_lt : ∀ k : Fin 8, 2 ^ 58 / P k < 2 ^ 32 := by decide +kernel

end Refine.GlazeSamples.Inner.Own
