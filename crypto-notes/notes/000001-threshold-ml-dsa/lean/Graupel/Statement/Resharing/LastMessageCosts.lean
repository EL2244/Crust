import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Resharing.LastMessage
open Graupel.LastMessage Graupel.Reductions
/-! # Graupel across resharing: the costs of the reductions for the count at the last message

The reductions to the hash, to ML-KEM and to the PRF are those of the first claim, whose costs are stated for both
moments.

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once.
The claims bind calls alone, so each row has content through its written layers. The work that no claim counts is that
of Costs and Solvers. At the caps it holds the evaluator on each block (any function, and about 2 ^ 101 cycles for the
reference code), the reduction's two public tables of 2 ^ 38.3 entries (about 2 ^ 72 gates once), up to 2 ^ 91.6 written
values that a call in superposition reads, and private random oracles on unboundedly many points. The layer toWide also
draws an ML-KEM key pair for each of the 128 places of each committee, and no cap bounds the number of committees. The
layer watch adds a record of the signing runs, which it searches once, at the end. -/
noncomputable section
namespace Graupel.Reshare.LastMessage.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))
/-- The chain of layers down to the ideal signer. -/
def central := (((((toWide F C).comp (watch (rosters E C) caps)).comp
  (Reductions.control (rosters E C) (links F C) caps _)).comp (toHanded (rosters E C) (links F C) caps _)).comp
  (toHeld (rosters E C) _)).comp (toSign (rosters E C) caps (2 ^ 32) _)
/-- The chain down to the game with a uniform table. -/
def tableless := (central F C).comp (toCore engine.toEngine)
/-- The chain down to the game on fresh blocks. -/
def freshBlocks := (tableless F C).comp toInner
/-- The reduction to ring-LWE under the opening key. -/
def opening := (central F C).comp LastMessage.toOpening
/-- The reduction to circular security. -/
def circular := (central F C).comp LastMessage.toCircular
/-- The reduction to the generator. -/
def generator := (tableless F C).comp (Sign.Blind.toBlocks caps engine)
/-- The reduction to the lock's module-LWE for the secret number m. -/
def lock (m : Fin 5) :=
  ((freshBlocks F C).comp (Sign.Blind.toLock caps engine)).comp (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F C).comp (LastMessage.toForger caps engine)
set_option exponentiation.threshold 600 in
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  machinery F C A = advantage openingLwe ((opening F C).run A ()) +
    advantage Graupel.circular ((circular F C).run A ()) + advantage Graupel.generator ((generator F C).run A ()) +
    ∑ m, advantage lockLwe ((lock F C m).run A ()) ∧
  core F C A = World.rom.nma65 true ((forger F C).run A)
/-- For an adversary with at most qH calls of oracles and M messages, the reductions ask as in the first claim. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F) (qH M : ℕ),
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
  Asks ((generator F C).run A ()) (2 ^ 64) ∧ (∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((forger F C).run A x) (qH + 2 ^ 23 * (M + 2))
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, a quantum program
stands for each reduction. It answers a call in superposition by a routine of at most 2 oracle calls, so it makes at most
4 q calls in 4 d layers of the usual model. It makes at most 2 ^ 23 (M + 2) + 2 h classical oracle calls, and m classical
calls to its problem. The mark o says whether calls to the problem count as oracle calls, which holds for the forger
alone. At most one call of the forger's routine goes to the hash of FIPS 204. -/
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C
  (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (P : Layer (Given F) (Moves F) (Forgery (types L kem.EK)) I R α) (o : Bool) (m : ℕ) : Prop :=
    ∀ a, Lifts P (fun _ => o) B a 2 q d (2 ^ 23 * (M + 2) + 2 * h) m
  Row (opening F C) false 1 ∧ Row (circular F C) false 1 ∧ Row (generator F C) false (2 ^ 64) ∧
  (∀ m, Row (lock F C m) false (2 ^ 60 * 768 * 64)) ∧ Row (forger F C) true 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Graupel.Reshare.LastMessage.Solver
