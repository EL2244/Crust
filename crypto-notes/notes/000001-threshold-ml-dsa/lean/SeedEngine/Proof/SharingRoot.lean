import SeedEngine.Proof.Sharing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Powers of a root of `X⁵ + X² + 1` have unit differences where 2 is nilpotent -/
noncomputable section
namespace SeedEngine.Proof
open Polynomial

section
variable {R : Type} [CommRing R] {w : R}

theorem isUnit_add_two_mul (h2 : IsNilpotent (2 : R)) {u : R} (hu : IsUnit u) (c : R) : IsUnit (u + 2 * c) :=
  ((Commute.all _ _).isNilpotent_mul_right h2).isUnit_add_left_of_commute hu (Commute.all _ _)

theorem root_isUnit (hw : w ^ 5 + w ^ 2 + 1 = 0) : IsUnit w :=
  IsUnit.of_mul_eq_one (-(w ^ 4 + w)) (by linear_combination -hw)

theorem root_sub_one_isUnit (h2 : IsNilpotent (2 : R)) (hw : w ^ 5 + w ^ 2 + 1 = 0) : IsUnit (w - 1) := by
  refine isUnit_of_dvd_unit ⟨-(w ^ 4 + w ^ 3 + w ^ 2 + 2 * w + 2), ?_⟩ (isUnit_add_two_mul h2 isUnit_one 1)
  linear_combination hw

theorem root_pow_31 (hw : w ^ 5 + w ^ 2 + 1 = 0) : (2 : R) ∣ w ^ 31 - 1 :=
  ⟨-12 + 11 * w - 22 * w ^ 2 + 17 * w ^ 3 - 18 * w ^ 4, by
    linear_combination ((23) * w ^ 0 + (-22) * w ^ 1 + (21) * w ^ 2 + (-12) * w ^ 3 + (15) * w ^ 4 + (-11) * w ^ 5 + (7) * w ^ 6 + (-10) * w ^ 7 + (5) * w ^ 8 + (-5) * w ^ 9 + (6) * w ^ 10 + (-2) * w ^ 11 + (4) * w ^ 12 + (-3) * w ^ 13 + (1) * w ^ 14 + (-3) * w ^ 15 + (1) * w ^ 16 + (-1) * w ^ 17 + (2) * w ^ 18 + (1) * w ^ 20 + (-1) * w ^ 21 + (-1) * w ^ 23 + (1) * w ^ 26) * hw⟩

theorem root_pow_sub_one_isUnit (h2 : IsNilpotent (2 : R)) (hw : w ^ 5 + w ^ 2 + 1 = 0) {k : ℕ} (h0 : 0 < k) (hk : k < 31) :
    IsUnit (w ^ k - 1) := by
  have inv : ∀ k < 31, 0 < k → ∃ m < 31, k * m % 31 = 1 := by decide
  obtain ⟨m, -, hm⟩ := inv k hk h0
  obtain ⟨c, hc⟩ := (root_pow_31 hw).trans (sub_one_dvd_pow_sub_one (w ^ 31) (k * m / 31))
  refine isUnit_of_dvd_unit (sub_one_dvd_pow_sub_one (w ^ k) m) ?_
  have h1 : (w ^ k) ^ m = w * (w ^ 31) ^ (k * m / 31) := by
    rw [← pow_mul, ← pow_mul, ← pow_succ']
    congr 1
    omega
  rw [show (w ^ k) ^ m - 1 = w - 1 + 2 * (w * c) by linear_combination h1 + w * hc]
  exact isUnit_add_two_mul h2 (root_sub_one_isUnit h2 hw) _

/-- The first 31 powers of the root have unit differences. -/
theorem root_pow_apart (h2 : IsNilpotent (2 : R)) (hw : w ^ 5 + w ^ 2 + 1 = 0) {j l : ℕ} (hj : j < 31) (hl : l < 31)
    (h : j ≠ l) : IsUnit (w ^ j - w ^ l) := by
  wlog hlt : l < j generalizing j l
  · simpa using (this hl hj h.symm (by omega)).neg
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [show w ^ (l + k + 1) - w ^ l = w ^ l * (w ^ (k + 1) - 1) by ring]
  exact ((root_isUnit hw).pow l).mul (root_pow_sub_one_isUnit h2 hw (by omega) (by omega))
end

end SeedEngine.Proof
