import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Resharing.Claim
import Graupel.Statement.Resharing.Kem
open Graupel.Reductions
/-! # Graupel across resharing: what the reductions ask of their problems

Lean counts calls, and no gates, time or memory. Each reduction is one layer around the adversary, which it runs once.
The claims bind calls alone, so each row has content through its written layers. The work that no claim counts is that
of Costs and Solvers. At the caps it holds the evaluator on each block (any function, and about 2 ^ 101 cycles for the
reference code), the reduction's two public tables of 2 ^ 38.3 entries (about 2 ^ 72 gates once), up to 2 ^ 91.6 written
values that a call in superposition reads, and private random oracles on unboundedly many points. The layer toWide also
draws an ML-KEM key pair for each of the 128 places of each committee, and no cap bounds the number of committees. -/
noncomputable section
namespace Graupel.Reshare.Solver
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)

/-! ## The reductions as single layers -/
/-- The reduction to ML-KEM. -/
def capsules := (players F C (verdict F moment (Apart F))).comp (toKem F C)
/-- The reduction to the PRF under the keys of one level. -/
def prf (level : ℕ) := (players F C (verdict F moment (Apart F))).comp (toPrf F C level)
/-- The chain of layers down to the ideal signer. -/
def central := ((((toWide F C).comp (Reductions.control (rosters E C) (links F C) caps _)).comp
  (toHanded (rosters E C) (links F C) caps _)).comp (toHeld (rosters E C) _)).comp
  (toSign (rosters E C) caps (2 ^ 32) _)
/-- The chain down to the game with no table. -/
def tableless := (central F C).comp (toCore engine.toEngine)
/-- The chain down to the game on fresh blocks. -/
def freshBlocks := (tableless F C).comp toInner
/-- The reduction to ring-LWE under the opening key. -/
def opening := (central F C).comp toOpening
/-- The reduction to circular security. -/
def circular := (central F C).comp toCircular
/-- The reduction to the generator. -/
def generator := (tableless F C).comp (toBlocks caps engine)
/-- The reduction to module-LWE for lock secret `m`. -/
def lock (m : Fin 5) := ((freshBlocks F C).comp (toLock caps engine)).comp (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F C).comp (toForger caps engine)
set_option exponentiation.threshold 600 in
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (A : Adversary F),
  outer F C moment A = collision F ((toCollision F C).run A ()) +
    max 0 ((kems L kem true).chance ((capsules F C moment).run A) - (kems L kem false).chance ((capsules F C moment).run A)) +
    ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((prf F C moment level).run A ()) ∧
  machinery F C A = advantage openingLwe ((opening F C).run A ()) +
    advantage Graupel.circular ((circular F C).run A ()) + advantage Graupel.generator ((generator F C).run A ()) +
    ∑ m, advantage lockLwe ((lock F C m).run A ()) ∧
  core F C A = World.rom.nma65 true ((forger F C).run A)

/-! ## The counts -/
/-- For an adversary with at most qH calls of oracles and M messages: the reduction to ML-KEM makes at most 2 ^ 9 (M + 2)
calls, and each reduction to the PRF at most 2 ^ 14 (M + 2). The others ask as in the claim on signing. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (A : Adversary F) (qH M : ℕ),
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  (∀ x, Asks ((capsules F C moment).run A x) (2 ^ 9 * (M + 2))) ∧
  (∀ level, Asks ((prf F C moment level).run A ()) (2 ^ 14 * (M + 2))) ∧
  Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
  Asks ((generator F C).run A ()) (2 ^ 64) ∧ (∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((forger F C).run A x) (qH + 2 ^ 23 * (M + 2))
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, a quantum program
stands for each reduction. It makes at most k oracle calls for each call in superposition, 2 ^ 23 (M + 2) + k h classical
oracle calls, and m classical calls to its problem. The usual model doubles k. The mark o says whether calls to the
problem count as oracle calls, which holds for the forger alone. At most one of the forger's two calls goes to the hash
of FIPS 204. -/
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment
  (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (P : Layer (Given F) (Moves F) (Forgery (types L kem.EK)) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts P (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toCollision F C) false 1 0 ∧ Row (capsules F C moment) false 1 (2 ^ 9 * (M + 2)) ∧
  (∀ level, Row (prf F C moment level) false 1 (2 ^ 14 * (M + 2))) ∧ Row (opening F C) false 2 1 ∧
  Row (circular F C) false 2 1 ∧ Row (generator F C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0

/-! ## The reduction to one capsule -/
/-- The reduction to IND-CCA of ML-KEM with one capsule: the machine s and capsule number j for it. -/
def cca (s : Seat L) (j : ℕ) := (players F C (verdict F moment (Apart F))).comp ((toKem F C).comp (toCca s j))
/-- It is the reduction that the sum over single capsules names. It asks its problem to open at most 2 ^ 40 capsules, and a
quantum program stands for it as for the others. -/
def CcaRows : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (s : Seat L) (j : ℕ),
  (∀ A : Adversary F, (cca F C moment s j).run A = (toCca s j).run ((toKem F C).run (caller F C moment A)) ∧
    ∀ x, Asks ((cca F C moment s j).run A x) (2 ^ 40)) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    ∀ a, Lifts (cca F C moment s j) (fun _ => false) B a 1 q d (2 ^ 23 * (M + 2) + 1 * h) (2 ^ 40)

/-! ## The keys of the PRF -/
/-- On each path the calls name at most N keys, counting those of S. -/
def Names {Q κ α : Type} {R : Q → Type} (key : Q → κ) : Prog Q R α → Finset κ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, S, N => ∀ b ∈ p.support, Names key (k b) S N
  | .ask x k, S, N => #(insert (key x) S) ≤ N ∧ ∀ r, Names key (k r) (insert (key x) S) N
/-- The keys of the set-up are one for each pair of places in committee 0 and one for each machine. The cap on requests
bounds the others: a coin key for each request, 128 stored keys, and 2 ^ 8 secrets of capsules or pair keys of runs. -/
def keysAt (L : Line) : ℕ → ℕ | 1 => 2 ^ 14 + 128 * (L.last + 1) | 2 => 2 ^ 32 | 6 => 2 ^ 39 | _ => 2 ^ 40
/-- For each adversary, the reduction to the PRF at a level asks under so many keys at most. -/
def KeyRows : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C moment (A : Adversary F) (level : ℕ),
  Names Prod.fst ((prf F C moment level).run A ()) ∅ (keysAt L level)
end Graupel.Reshare.Solver
