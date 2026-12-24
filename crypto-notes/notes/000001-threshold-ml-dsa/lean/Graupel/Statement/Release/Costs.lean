import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Release.Claim
open Graupel.Lock Graupel.Reductions
/-! # Graupel: what the reductions for the count at a true release ask of their problems

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once.
The counts are those at the last message, and so is the work that no claim counts (see LastMessage.Costs), with these
changes. No layer keeps a record of signing runs above the ideal signer. For each attempt of a last message, the
reduction to the PRF reads two ciphertexts under up to 128 shares and forms the five products and nine hashes again. It
keeps up to 2 ^ 67 entries at the caps, and a scan over them gives its verdict. The solvers that play the ideal signer keep
one value μ for each attempt. At the last honest message of an attempt, each lattice reduction and the forger form the two
encryptions and the five products of each honest signer once more. As written, Agreed evaluates the block for each pair of
signers, about 2 ^ 112 cycles at the caps, and an implementation keeps the block and evaluates it once, at about 2 ^ 101
(computed). -/
noncomputable section
namespace Graupel.Release
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)

/-- For an adversary with at most qH calls of oracles and M messages: the reduction to the PRF asks for at most 2 ^ 14
(M + 2) values; those to the opening key and to circular security ask once; the reduction to the generator asks for at
most 2 ^ 64 blocks, and that to each lock secret for at most 2 ^ 60 * 768 * 64 rows; and the key-only forger calls the
hash at most qH + 2 ^ 23 (M + 2) times. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (qH M : ℕ),
  Bounded F T N A qH M →
  Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks (toOpening.run (central F T N C A) ()) 1 ∧
  Asks (toCircular.run (central F T N C A) ()) 1 ∧
  Asks ((toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) ∧
  (∀ m, Asks ((reduction (Sign.setup caps engine) m).run ((toLock caps engine).run (freshBlocks F T N C A)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((LastMessage.toForger caps engine).run (freshBlocks F T N C A) x) (qH + 2 ^ 23 * (M + 2))

namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The layers from the adversary down to one ideal signer, as one layer. It runs the evaluator for the honest parties. -/
def central := ((((toWide F T N C).comp (Reductions.control (rosters E T N C) (links F T N C) caps _)).comp
  (toHanded (rosters E T N C) (links F T N C) caps _)).comp (toHeld (rosters E T N C) _)).comp
  (toSign (rosters E T N C) caps 0 _)
/-- The same, once the table is uniform. -/
def tableless := (central F T N C).comp (toCore engine.toEngine)
/-- The same, once the blocks are fresh. -/
def freshBlocks := (tableless F T N C).comp toInner
/-- The reduction to ring-LWE under the opening key. -/
def opening := (central F T N C).comp toOpening
/-- The reduction to circular security. -/
def circular := (central F T N C).comp toCircular
/-- The reduction to the generator. -/
def generator := (tableless F T N C).comp (toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number m. -/
def lock (m : Fin 5) := ((freshBlocks F T N C).comp (toLock caps engine)).comp (reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F T N C).comp (LastMessage.toForger caps engine)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  advOpening F T N C A = advantage openingLwe ((opening F T N C).run A ()) ∧
  advCircular F T N C A = advantage Graupel.circular ((circular F T N C).run A ()) ∧
  advGenerator F T N C A = advantage Graupel.generator ((generator F T N C).run A ()) ∧
  advLock F T N C A = ∑ m, advantage lockLwe ((lock F T N C m).run A ()) ∧
  advForgery F T N C A = World.rom.nma65 true ((forger F T N C).run A)
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, each
reduction makes at most k oracle calls for each call in superposition, 2 ^ 23 (M + 2) + k h classical oracle calls,
and m classical calls to its problem. The mark o says whether calls to the problem count as oracle calls, which holds
for the forger alone, whose problem answers the hash of FIPS 204. Of the forger's two calls, at most one goes to that
hash. This is stated before the routines are unrolled, and the usual model has the count 4 q alone. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : QuantumAdversary F T N) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toPrf F T N C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (toCollision F T N C) false 1 0 ∧
  Row (opening F T N C) false 2 1 ∧
  Row (circular F T N C) false 2 1 ∧ Row (generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F T N C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Solver
end Graupel.Release
