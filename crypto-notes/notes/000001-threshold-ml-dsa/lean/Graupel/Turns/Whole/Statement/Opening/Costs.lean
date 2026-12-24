import Graupel.Turns.Whole.Statement.Costs
import Graupel.Turns.Whole.Statement.Opening.Claim
/-! # Graupel with tokens, the count at the opening: what the reductions ask of their problems

These are the claims of Graupel/Turns/Whole/Statement/Costs for the reductions of this count, which run with no layer watch
and end in the solvers of Graupel's count at its first online round. PrfCosts and OneSize hold for each goal, so they
cover this one, and PairHosted covers the first row of Lifted here. The work that no claim counts is listed there, with
figures that hold for this count too, and in Graupel/Statement/Costs. -/
noncomputable section
namespace Graupel.Turns.Whole.Opening
open Classical Finset Common Common.Threshold
open Graupel.Proof Graupel.Reductions
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Solver (capped served)

/-- The counts of Graupel.Turns.Whole.Costs. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
  (qH M : ℕ), Bounded F Z A qH M →
  Asks (Sign.Tokens.Listed.toOpening.run (carried F Z C A flag) ()) 1 ∧
  Asks (Sign.Tokens.Listed.toCircular.run (carried F Z C A flag) ()) 1 ∧
  Asks ((Sign.Tokens.Listed.toBlocks caps engine).run (tableless F Z C A flag) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Tokens.Listed.toLock caps engine).run (freshBlocks F Z C A flag)) ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((toForger caps engine).run (freshBlocks F Z C A none) x) (qH + 2 ^ 17 * (M + 2))

namespace Solver
open Whole.Solver (Lifting)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
/-- The reduction to ring-LWE under the opening key. -/
def opening := (Whole.Solver.carried (toWide F Z C) flag).comp Sign.Tokens.Listed.toOpening
/-- The reduction to circular security. -/
def circular := (Whole.Solver.carried (toWide F Z C) flag).comp Sign.Tokens.Listed.toCircular
/-- The reduction to the generator. -/
def generator := (Whole.Solver.tableless (toWide F Z C) flag).comp (Sign.Tokens.Listed.toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number m. -/
def lock (m : Fin 5) := ((Whole.Solver.freshBlocks (toWide F Z C) flag).comp (Sign.Tokens.Listed.toLock caps engine)).comp
  (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (Whole.Solver.freshBlocks (toWide F Z C) none).comp (toForger caps engine)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C (A : Adversary F Z (Forgery types)),
  machinery F Z C A = advantage openingLwe ((opening F Z C).run A ()) + advantage Graupel.circular ((circular F Z C).run A ()) +
    advantage Graupel.generator ((generator F Z C).run A ()) + ∑ m, advantage lockLwe ((lock F Z C m).run A ()) + 2 ^ (-131.9 : ℝ) ∧
  advForgery F Z C A = World.rom.nma65 true ((forger F Z C).run A)
/-- The rows of the reductions that the quantum bound names. Of the forger's two calls, at most one goes to the hash of
FIPS 204. This is stated before the routines are unrolled, and the usual model has the count 4 q in 4 d layers alone. The
forger's classical calls of that hash are bounded only by the count of all its classical oracle calls. At 2 ^ 100 messages
its term in M is 2 ^ 124, where that of Costs is 2 ^ 117. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  Lifting B q d h M (toPairPrf F Z C (goal F Z)) false 1 (2 ^ 13 * M) ∧ Lifting B q d h M (toCollision F Z C) false 1 0 ∧
  Lifting B q d h M (opening F Z C) false 2 1 ∧ Lifting B q d h M (circular F Z C) false 2 1 ∧
  Lifting B q d h M (generator F Z C) false 2 (2 ^ 64) ∧
  (∀ m, Lifting B q d h M (lock F Z C m) false 2 (2 ^ 60 * 768 * 64)) ∧
  Lifting B q d h M (forger F Z C) true 2 0 ∧ ∀ a n m, (capped (served (forger F Z C) B) (fun _ => true) a n m).Meets
    (fun _ => false) (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Solver
end Graupel.Turns.Whole.Opening
