import Graupel.Statement.Costs
import Graupel.Statement.LastMessage.Reductions
import Graupel.Statement.Quantum
import Graupel.Statement.Reductions.Lifting
open Graupel.Lock Graupel.Reductions
/-! # Graupel: what the reductions for the count at the last message ask of their problems

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once.
The PRF's game and the forger's have no cap, and the claims count their calls. The search for a collision of the hash
calls no game, so Costs has no row for it. The forger's count of hash calls passes 2 ^ 87 at 2 ^ 64 messages, so its term
is read at that count. The count is loose, since its proof also pays for calls of private oracles.

The work that no claim counts is that of the first reductions, which Costs and Solvers describe. The figures are those at
the caps.
* Each reduction runs the evaluator E on each block, and E may be any function (about 2 ^ 101 cycles for the reference
  code, by proofs/graupel.md).
* The reduction to key-only forgery draws from a continuous Gaussian and reads two public tables of 2 ^ 38.3 entries, which take about
  2 ^ 72 gates once by the estimate of proofs/graupel.md, and which depend on no key and no instance.
* The reductions hold what they have written, and a call in superposition reads it: 2 ^ 91.6 values of programmed
  matrices for the lock's solvers, 2 ^ 84.6 values of streams for these, the generator's solver and the forger, up to
  2 ^ 64 written cells of the hash, and up to 2 ^ 67 opened commitments.
* The oracle calls that Lifted counts include calls of private random oracles on unboundedly many points, with H among
  them for all solvers but the forger. So each term of the quantum bound is an advantage beside random oracles.
* The layer `watch` adds a record of the signing runs, which it searches once, at the end. This search, the test of the
  PRF's solver on finished requests and the search for a collision are written as scans over all entries or pairs. With
  an index on the records they take about linear time. -/
noncomputable section
namespace Graupel.LastMessage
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
  Asks ((toPrf F T N .answered C).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks (toOpening.run (central F T N C A) ()) 1 ∧
  Asks (toCircular.run (central F T N C A) ()) 1 ∧
  Asks ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) ∧
  (∀ m, Asks ((reduction (Sign.setup caps engine) m).run ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A)) ())
    (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((toForger caps engine).run (freshBlocks F T N C A) x) (qH + 2 ^ 23 * (M + 2))

namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The layers from the adversary down to one ideal signer, as one layer. It runs the evaluator for the honest parties. -/
def central := (((((toWide F T N C).comp (watch (rosters E T N C) caps)).comp
  (Reductions.control (rosters E T N C) (links F T N C) caps _)).comp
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
def generator := (tableless F T N C).comp (Sign.Blind.toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number `m`. -/
def lock (m : Fin 5) := ((freshBlocks F T N C).comp (Sign.Blind.toLock caps engine)).comp (reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F T N C).comp (toForger caps engine)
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
  Row (toPrf F T N .answered C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (toCollision F T N C) false 1 0 ∧
  Row (opening F T N C) false 2 1 ∧
  Row (circular F T N C) false 2 1 ∧ Row (generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F T N C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Solver
end Graupel.LastMessage
