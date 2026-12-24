import Moulin.Proof.Signer.Whole.Prep
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games
open scoped ENNReal

theorem two_ne : (2 : Fp) ≠ 0 := by
  intro h
  have : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).1 (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd two_pos this) (by norm_num)
theorem root_spec (a : Fp) : 2 * (sqrtLow (a * a)).val < P ∧ sqrtLow (a * a) * sqrtLow (a * a) = a * a := by
  refine epsilon_spec (p := fun s : Fp => 2 * s.val < P ∧ s * s = a * a) ?_
  by_cases h : 2 * a.val < P
  · exact ⟨a, h, rfl⟩
  · refine ⟨-a, ?_, neg_mul_neg a a⟩
    have h0 : a ≠ 0 := by rintro rfl; exact h (by rw [ZMod.val_zero]; norm_num)
    have := ZMod.val_lt a
    have odd : 2 * a.val ≠ P := by unfold P; omega
    rw [ZMod.neg_val, if_neg h0]
    omega
end Moulin.Proof.Up
