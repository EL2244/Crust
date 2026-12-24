import Graupel.Statement.Release.Claim
import Graupel.Witness.RunSpec
/-! # Graupel: six terms of the bound vanish for a forger that wins

A bound of this form would say nothing if one of its terms were at least the chance of forgery for all adversaries, as it is
when a reduction ends in a game that nobody can win. The forger with unbounded time of RunSpec reads the public key alone
and wins with chance 1 (Won). For this forger the terms on the PRF, the hash, the opening key, circular security, the
generator and the lock are 0. It sends no message, so the claims do not run the reductions' answers to requests. The last claim is a control: the bound fails with 0 in place of the term on key-only forgery. -/
noncomputable section
namespace Graupel.Control
open Common Common.Threshold Finset

/-- For this forger the six terms on the mechanism are 0, in the bound at the first online round. -/
def Silent : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  let A : Adversary F T N := fun y => breaker F T N y.1.pk msg
  advPrf F T N C A .opened = 0 ∧ advCollision F T N C A = 0 ∧ advOpening F T N C A = 0 ∧ advCircular F T N C A = 0 ∧
    advGenerator F T N C A = 0 ∧ advLock F T N C A = 0
/-- In the bound at a true release, the term on the PRF and the sum of the four terms on the evaluation and the lock are 0. -/
def SilentAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, #C < T →
  let A : Adversary F T N := fun y => breaker F T N y.1.pk msg
  Release.advPrf F T N C A = 0 ∧ Release.machinery F T N C A = 0
/-- Control: the claim Unforgeable with 0 in place of the term on key-only forgery is false. -/
def KeyTermNeeded : Prop := ¬ ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N .opened C A ≤ bound (calls qH M) ε (advPrf F T N C A .opened + advCollision F T N C A)
    (advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A) 0
end Graupel.Control
