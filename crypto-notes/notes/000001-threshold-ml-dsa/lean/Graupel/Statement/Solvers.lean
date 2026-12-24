import Graupel.Statement.Quantum
import Graupel.Statement.Reductions.Lifting
open Graupel.Reductions
/-! # Graupel: the reductions are quantum programs with counted calls

The bound for a quantum adversary names the advantages of reductions that run on its shadow. Each reduction is one layer
around the adversary, and a quantum program stands for its run: it has the same chance in the problem's game. The program
may call the layer's private random oracles in superposition. Challengers shows that all problems but the collision of
the hash, which calls no game, are games of the kind that this covers, key-only forgery among them.

Lean counts calls, and no gates, time or memory. Three costs lie outside the counts.
* Each solver runs the evaluator on each block, and the reduction to key-only forgery reads two public tables of 2 ^ 38.3 entries (about 2 ^ 72 gates once), as Costs says.
* To answer a call in superposition, a solver reads what its layers have written. The lock's solvers read the matrices
  that they have programmed, 2 ^ 91.6 values at the cap on attempts. These solvers, the generator's and the forger also
  read the streams written for each block, 2 ^ 84.6 values at the cap on blocks. The lock's solvers and the forger read
  up to 2 ^ 64 written cells of the hash, and all solvers that hold toHanded read the list of up to 2 ^ 67 opened
  commitments. This takes memory of that size with addresses in superposition, or a scan of it at each call.
* The solvers keep private random oracles, and for all but the forger H on all byte strings is among them. The
  forger keeps the coin's oracle, whose inputs are also unbounded. So all terms are advantages beside a random oracle.
  To do without it, a solver needs a quantum-secure PRF, or a cut to inputs of bounded length and a function that is
  independent on 2 k q + n points, where n is the count of classical oracle calls (2 ^ 23 (M + 2) + k h in Lifted below,
  over 2 ^ 87 at 2 ^ 64 messages). A polynomial of that degree costs about as many products at each call. No claim
  takes this step or prices it. -/
noncomputable section
namespace Graupel.Solver
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The reductions as single layers -/
/-- The chain down to the game with one ideal party. -/
def central := ((((toWide F T N C).comp (Reductions.control (rosters E T N C) (links F T N C) caps _)).comp
  (toHanded (rosters E T N C) (links F T N C) caps _)).comp (toHeld (rosters E T N C) _)).comp
  (toSign (rosters E T N C) caps 0 _)
/-- The chain down to the game with a uniform table. -/
def tableless := (central F T N C).comp (toCore engine.toEngine)
/-- The chain down to the game on fresh blocks. -/
def freshBlocks := (tableless F T N C).comp toInner
/-- The solver of ring-LWE under the opening key. -/
def opening := (central F T N C).comp toOpening
/-- The solver of circular security. -/
def circular := (central F T N C).comp toCircular
/-- The solver of the generator. -/
def generator := (tableless F T N C).comp (toBlocks caps engine)
/-- The solver for lock secret m. -/
def lock (m : Fin 5) := ((freshBlocks F T N C).comp (toLock caps engine)).comp (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger. -/
def forger := (freshBlocks F T N C).comp (toForger caps engine)
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary F T N),
  advOpening F T N C A = advantage openingLwe ((opening F T N C).run A ()) ∧
  advCircular F T N C A = advantage Graupel.circular ((circular F T N C).run A ()) ∧
  advGenerator F T N C A = advantage Graupel.generator ((generator F T N C).run A ()) ∧
  advLock F T N C A = ∑ m, advantage lockLwe ((lock F T N C m).run A ()) ∧
  advForgery F T N C A = World.rom.nma65 true ((forger F T N C).run A)

/-! ## The counts -/
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, each reduction
makes at most k oracle calls for each call in superposition, 2 ^ 23 (M + 2) + k h classical oracle calls, and m classical
calls to its problem. The mark o says whether calls to the problem count as oracle calls, which holds for the forger
alone, whose problem answers the hash of FIPS 204. Of the forger's two calls, at most one goes to that hash.
This is stated before the routines are unrolled, and the usual model, which doubles k, has the count 4 q alone. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (B : QuantumAdversary F T N) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toPrf F T N .opened C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (toCollision F T N C) false 1 0 ∧ Row (opening F T N C) false 2 1 ∧
  Row (circular F T N C) false 2 1 ∧ Row (generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F T N C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F T N C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Graupel.Solver
