import Graupel.Turns.Whole.Statement.Opening.Costs
import Graupel.Turns.Whole.Statement.Pass.Claim
import Graupel.Turns.Whole.Statement.Streams
/-! # Graupel with tokens, the count at a pass: what the reductions ask of their problems

These are the claims of Graupel/Turns/Whole/Statement/Costs and Streams for the reductions of this count. Lean counts
calls, and no gates, time or memory. The work that no claim counts is listed in Whole/Statement/Costs, with these changes.
The layer watch is absent. For each attempt of a step R3, the reduction to the PRF reads two ciphertexts under up to 128
shares and forms the five products and eight hashes again. It keeps up to 7 * 2 ^ 64 entries at the caps, and a scan over
them gives its verdict. With no index the scan compares all pairs of entries, in about 2 ^ 134 steps (estimated). The
lattice reductions keep one value μ for each attempt. The two further terms on PRFs in Unforgeable are those of Approvals,
which PrfCosts, OneSize and OnStreams of those files cover. PairHosted covers the first row of Lifted here. No claim reads the term of toPairPrf at KMAC. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Solver (capped served)

/-- For an adversary with at most qH calls of oracles and M messages: the reduction to the PRF asks for at most 2 ^ 13 M
values, each on an input that names the pair i ≤ j of its key, and the other counts are those of Whole.Costs. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
  (qH M : ℕ), Bounded F Z A qH M → let pairs := (toPairPrf F Z C).run A ()
  Asks pairs (2 ^ 13 * M) ∧ Law.Calls (fun c => ¬ (c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2)) pairs 0 ∧
  Asks (toOpening.run (Opening.carried F Z C A flag) ()) 1 ∧
  Asks (toCircular.run (Opening.carried F Z C A flag) ()) 1 ∧
  Asks ((toBlocks caps engine).run (Opening.tableless F Z C A flag) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (Opening.freshBlocks F Z C A flag)) ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((LastMessage.toForger caps engine).run (Opening.freshBlocks F Z C A none) x) (qH + 2 ^ 17 * (M + 2))
/-- The reduction toPairPrf, which also keeps the inputs that honest parties hashed in their steps, and returns them beside
its verdict. -/
def toPairListed {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) :
    Layer (Given E) (Moves F Z) (Forgery types) Unit PairCall.Ans (Bool × List (Hashed E)) :=
  Release.recorded (Whole.toPairListed F Z C (barred F Z (α := Unit))) [] (fun x s r l => entries F Z s.1 x r.1 ++ l)
    fun f s l => (fun b => (decide b, s.2)) <$> (clean F Z l f s.1).via fun z => call (Sum.inr z)
/-- The claim OneSize of Whole/Statement/Costs for the reduction of this count. At a PRF whose input holds neither the size
of the crew nor the guard, two calls that differ in these alone win pairPrf. The reduction makes
no such calls, unless two inputs that honest parties hashed in the run have one hash. The claim holds for each adversary,
the shadow of a quantum one among them. -/
def OneSize : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types)),
  let listed := (toPairListed F Z C).run A ()
  Prod.fst <$> listed = (toPairPrf F Z C).run A () ∧
  Leaves (fun y => SameSize y.2 ∨ Collides F y.1.2) (withCalls listed) ∧
  (pairPrf F false).chance (fun _ => (fun y => decide (Collides F y.2)) <$> listed) ≤ advCollision F Z C A
/-- The claim OnStreams of Whole/Statement/Streams for the reduction of this count. Let the PRF read each answer from the
stream G on an input with neither the size of the crew nor the guard, and let each answer that is read from an ideal stream
lie within δ of the uniform law. Then the term on the PRF is at most the advantage of the same reduction against the
streams, one more term on collisions and a term in δ. The bounds leave these two terms out. The claim reads the count of
messages alone, so it also holds for the shadow of a quantum adversary. Lifted has no row for the reduction on streams. -/
def OnStreams : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
  (M : ℕ) (V : PairCall → Type) (ν : (z : PairCall) → PMF (V z)) (G : Key → (z : PairCall) → V z)
  (read : (c : PairCall) → V (strip c) → c.Ans) (δ : ℝ), (∀ x, Law.Calls (!Move.isOracle ·) (A x) M) →
  (∀ c k, F.prf k c.2 = read c (G k (strip c))) → (∀ c, Close ((ν (strip c)).map (read c)) (PairCall.dist c) δ) →
  let B := ((toPairPrf F Z C).run A ()).via fun c => read c <$> call (strip c)
  advantage (pairPrf F) ((toPairPrf F Z C).run A ()) ≤ advantage (streamPrf ν G) B + advCollision F Z C A + 2 ^ 14 * M * δ ∧
    Asks B (2 ^ 13 * M) ∧ Law.Calls (fun z => strip z ≠ z) B 0

namespace Solver
open Whole.Solver (Lifting)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
/-- The reduction to ring-LWE under the opening key. -/
def opening := (Whole.Solver.carried (toWide F Z C) flag).comp toOpening
/-- The reduction to circular security. -/
def circular := (Whole.Solver.carried (toWide F Z C) flag).comp toCircular
/-- The reduction to the generator. -/
def generator := (Whole.Solver.tableless (toWide F Z C) flag).comp (toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number m. -/
def lock (m : Fin 5) := ((Whole.Solver.freshBlocks (toWide F Z C) flag).comp (toLock caps engine)).comp
  (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (Whole.Solver.freshBlocks (toWide F Z C) none).comp (LastMessage.toForger caps engine)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C (A : Adversary F Z (Forgery types)),
  advOpening F Z C A = advantage openingLwe ((opening F Z C).run A ()) ∧
  advCircular F Z C A = advantage Graupel.circular ((circular F Z C).run A ()) ∧
  advGenerator F Z C A = advantage Graupel.generator ((generator F Z C).run A ()) ∧
  advLock F Z C A = ∑ m, advantage lockLwe ((lock F Z C m).run A ()) ∧
  advForgery F Z C A = World.rom.nma65 true ((forger F Z C).run A)
/-- The rows of the reductions that QuantumUnlessBarred names, with the counts and limits of Whole.Solver.Lifted. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  Lifting B q d h M (toPairPrf F Z C) false 1 (2 ^ 13 * M) ∧ Lifting B q d h M (toCollision F Z C) false 1 0 ∧
  Lifting B q d h M (opening F Z C) false 2 1 ∧ Lifting B q d h M (circular F Z C) false 2 1 ∧
  Lifting B q d h M (generator F Z C) false 2 (2 ^ 64) ∧
  (∀ m, Lifting B q d h M (lock F Z C m) false 2 (2 ^ 60 * 768 * 64)) ∧
  Lifting B q d h M (forger F Z C) true 2 0 ∧ ∀ a n m, (capped (served (forger F Z C) B) (fun _ => true) a n m).Meets
    (fun _ => false) (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Solver
end Graupel.Turns.Whole.Pass
