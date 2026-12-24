import Moulin.Proof.LockRelease
import Moulin.Proof.LockSeeds
/-! # Conditional release with locks: the theorem

The first step compares the real game with the hybrid one at `P^-3` an attempt, and the second compares the hybrid game with
the ideal one at `P^-6` a call of `hide`. -/
noncomputable section
namespace Moulin.Locks

theorem release : Release := fun ρ hρ m p hm n q A hA =>
  (abs_sub_le _ _ _).trans (add_le_add (first_step' hm hρ p n A) (second_step' ρ m p hρ n q A hA))
end Moulin.Locks
