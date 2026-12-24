import Graupel.Proof.GNormSpec
import Graupel.Proof.GNormTail
open Finset
namespace Mldsa.LawG.At120
open Mldsa.LawG.VU (LU)

theorem d_odd (k : ℕ) (hk : Odd k) : LU.d rho k = 0 := by
  unfold Law.d; split_ifs; exacts [rfl, (herm_lowcoeffs _ LU rho).2.2.2 k hk]
theorem d_two : LU.d rho 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [d_sq, VU.d_two]; simp)
theorem d_sq_le (j : ℕ) (hj : j ≤ 1000) : LU.d rho (2 * j) ^ 2 ≤ (VU.ubq j : ℝ) * (485 / 484) ^ (2 * j) := by
  have h0 : (0 : ℝ) ≤ VU.ubq j := by unfold VU.ubq Tab.bq; positivity
  by_cases h : j < 2
  · have : LU.d rho (2 * j) = 0 := by interval_cases j; exacts [by simp [Law.d], d_two]
    rw [this, zero_pow two_ne_zero]; positivity
  · rw [d_sq]; exact mul_le_mul_of_nonneg_right (VU.d_sq_le j (by omega) hj) (by positivity)

def Point (z X : ℚ) (a b : ℕ) : Prop := 0 ≤ z ∧ z ≤ 1 ∧ 0 < b ∧ (a : ℚ) / b = (z * (485 / 484)) ^ 2 ∧
  (horner a b VU.ub : ℚ) / 2 ^ 256 + (z * (120 / 121) / (4095 / 4096)) ^ 2001 * 124 ≤ X
instance (z X a b) : Decidable (Point z X a b) := by unfold Point; infer_instance

theorem partial_le {z X : ℚ} {a b : ℕ} (hp : Point z X a b) (n : ℕ) : ∑ k ∈ range n, LU.d rho k ^ 2 * (z : ℝ) ^ k ≤ X := by
  obtain ⟨h0, h1, hb, hab, hX⟩ := hp
  have z0 : (0 : ℝ) ≤ z := by exact_mod_cast h0
  have z1 : (z : ℝ) ≤ 1 := by exact_mod_cast h1
  have eab : ((a : ℝ) / b) = (z * (485 / 484)) ^ 2 := by
    have := congrArg (Rat.cast (K := ℝ)) hab
    push_cast at this; exact this
  have s1 : ∑ k ∈ range n, LU.d rho k ^ 2 * (z : ℝ) ^ k ≤ ∑ k ∈ range (2001 + n), LU.d rho k ^ 2 * (z : ℝ) ^ k :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => by positivity
  have s2 : ∑ k ∈ range 2001, LU.d rho k ^ 2 * (z : ℝ) ^ k ≤ horner a b VU.ub / 2 ^ 256 := by
    refine le_trans ?_ (horner_ge a b hb VU.ub)
    rw [show 2001 = 2 * 1000 + 1 by omega, Tab.sum_even _ fun k hk => by simp [d_odd k hk],
      show VU.ub.length = 1000 + 1 by decide +kernel]
    refine sum_le_sum fun i hi => (mul_le_mul_of_nonneg_right (d_sq_le i (by simp at hi; omega)) (by positivity)).trans ?_
    rw [eab, ← pow_mul, mul_pow, VU.ubq]; exact le_of_eq (by ring)
  have s3 := tail_even LU (ρ := rho) (y := z) (z := 4095 / 4096) 2001 n z0 (by norm_num) (by rw [rho_sq]; linarith) (by norm_num)
  have s4 : ∑ k ∈ range n, LU.d rho (2001 + k) ^ 2 * (z : ℝ) ^ (2001 + k) ≤ (z * (120 / 121) / (4095 / 4096)) ^ 2001 * 124 := by
    have e : ∀ k, LU.d rho (2001 + k) = LU.c rho (2001 + k) := fun k => if_neg (Nat.add_pos_left (by norm_num) k).ne'
    simp only [e]
    rw [rho_sq] at s3
    exact s3.trans (mul_le_mul_of_nonneg_left mean_kernel (pow_nonneg (div_nonneg (mul_nonneg z0 (by norm_num)) (by norm_num)) _))
  have s5 := (Rat.cast_le (K := ℝ)).2 hX
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] at s5
  rw [sum_range_add] at s1
  exact s1.trans ((add_le_add s2 s4).trans s5)

set_option maxRecDepth 100000
theorem points : ∀ i ∈ range 14, Point (zq.getD i 0) (Xq i) (((zq.getD i 0).num.toNat * 485) ^ 2) (((zq.getD i 0).den * 484) ^ 2) := by
  decide +kernel
theorem grown : ∀ j ∈ range 41, VU.ubq j * (485 / 484) ^ (2 * j) ≤ ubq j := by decide +kernel

theorem dbh : DBH (LU.d rho) where
  d0 := by simp [Law.d]
  d2 := d_two
  odd := d_odd
  le j h h' := (d_sq_le j (by omega)).trans (by
    have := (Rat.cast_le (K := ℝ)).2 (grown j (mem_range.2 (by omega)))
    push_cast at this; exact this)
  X i hi n := partial_le (points i (mem_range.2 hi)) n

theorem ctx {ι : Type} [Fintype ι] [DecidableEq ι] (hH : Fintype.card ι = 20480) {U : Matrix ι ι ℝ} (hU : Graupel.Rejection.Abstract.Flat U) :
    Ctx (LU.d rho) U := ⟨hH, hU, dbh⟩

end Mldsa.LawG.At120
