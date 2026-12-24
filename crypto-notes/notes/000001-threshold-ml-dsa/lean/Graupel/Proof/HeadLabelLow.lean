import Graupel.Proof.HeadLabelSize
noncomputable section
namespace Graupel.Proof.Head
open Finset Real Graupel.Proof.Head.Label

theorem Label.low_sum : check lowTerm 1770 (209 / 10 ^ 17) = true := by decide +kernel

theorem lowSum : LowSum := by
  have main := sum_le low_sum (f := fun k => 2 * ((5 / 10 ^ 19 + ‖zed k‖ * (2 / 10 ^ 18 + lattice k)) *
      exp (-(1977 / 10 ^ 8 * (k : ℝ) ^ 2)))) fun k h0 _ => by
    have a := zed_le h0
    have b := lattice_le (le_refl k)
    have c := lattice_nonneg k
    have e := c.trans b
    have d : exp (-(1977 / 10 ^ 8 * (k : ℝ) ^ 2)) ≤ drop (1977 / 10 ^ 8 * k ^ 2) :=
      exp_le_drop (by positivity) (by push_cast; exact le_rfl)
    rw [lowTerm]
    generalize drop _ = x at d ⊢
    push_cast
    gcongr
  have zero : lattice 0 ≤ 1 / 10 ^ 18 :=
    (lattice_le le_rfl).trans (by have := (Rat.cast_le (K := ℝ)).2 grid_zero; push_cast at this; exact this)
  have one := mul_le_mul (zed_le_one 0) (add_le_add_right zero (2 / 10 ^ 18))
    (add_nonneg (by positivity) (lattice_nonneg 0)) zero_le_one
  rw [LowSum, sum_range_succ' _ 1770, if_pos rfl, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, neg_zero, exp_zero,
    sum_congr rfl fun k _ => by rw [if_neg k.succ_ne_zero]]
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat] at main
  linarith
end Graupel.Proof.Head
