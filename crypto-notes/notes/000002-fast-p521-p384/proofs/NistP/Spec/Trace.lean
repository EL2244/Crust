import NistP.Spec.Params
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Ring

/-!
# The trace of Frobenius modulo small primes

Frobenius has the characteristic polynomial `T² - t T + p` with `t = p + 1 - n`. A rational subgroup of prime order
`ℓ` gives it a root modulo `ℓ`. This file finds the least prime with such a root.
-/
namespace NistP

/-- The trace of Frobenius. -/
def Params.trace (c : Params) : Int := c.p + 1 - c.n

/-- `T² - t T + p` has a root modulo `l`. -/
def Params.HasRoot (c : Params) (l : Nat) : Prop := ∃ r < l, ((r : Int) ^ 2 - c.trace * r + c.p) % l = 0

instance (c : Params) (l : Nat) : Decidable (c.HasRoot l) := by unfold Params.HasRoot; infer_instance

/-- STATUS: `T² - t T + p` is `T² + T + 1` modulo 2 on both curves; modulo 3 it is `T² + T + 2` on P-384 and
`T² + 1` on P-521. -/
theorem frobenius_mod :
    (-params384.trace % 2, params384.p % 2) = (1, 1) ∧ (-params521.trace % 2, params521.p % 2) = (1, 1) ∧
    (-params384.trace % 3, params384.p % 3) = (1, 2) ∧ (-params521.trace % 3, params521.p % 3) = (0, 1) := by
  decide +kernel

/-- STATUS: The least prime modulo which `T² - t T + p` has a root is 19 on P-384 and 5 on P-521. -/
theorem least_root :
    (∀ l ∈ [2, 3, 5, 7, 11, 13, 17], ¬params384.HasRoot l) ∧ params384.HasRoot 19 ∧
    (∀ l ∈ [2, 3], ¬params521.HasRoot l) ∧ params521.HasRoot 5 := by decide +kernel

end NistP
