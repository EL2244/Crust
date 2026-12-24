import Graupel.Statement.Costs
import Graupel.Statement.Reductions.Lifting
import Graupel.Statement.Release.Corollaries
import Graupel.Statement.Resharing.Release
open Graupel.Reductions
/-! # Graupel across resharing: the costs of the reductions for the count at a true release

Lean counts calls, and no gates, time or memory. The work that no claim counts is that of Resharing.Costs and of
Release.Costs: the evaluator on each block, the ciphertexts and products of each honest signer's build at each last
message, the forger's public tables, an ML-KEM key pair for each place of each committee, and private random oracles. Each
solver runs up to 2 ^ 40 encapsulations and decapsulations and 2 ^ 52.8 products. The reductions to ML-KEM and to the PRF
also keep a record of up to 2 ^ 67 entries and decide their last step by a scan of log and record (read, not proved).
ReleaseClear counts capsules and keys. -/
noncomputable section
namespace Graupel.Reshare.Release.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The reductions as single layers -/
/-- The reduction to ML-KEM. -/
def capsules := (noting F C (verdict F (Apart F))).comp (toKem F C)
/-- The reduction to the PRF under the keys of one level. -/
def prf (level : ℕ) := (noting F C (verdict F (Apart F))).comp (toPrf F C level)
/-- The chain of layers down to the ideal signer. -/
def central := ((((toWide F C).comp (Reductions.control (rosters E C) (links F C) caps _)).comp
  (toHanded (rosters E C) (links F C) caps _)).comp (toHeld (rosters E C) _)).comp
  (Graupel.Release.toSign (rosters E C) caps (2 ^ 32) _)
/-- The chain down to the game with no table. -/
def tableless := (central F C).comp (toCore engine.toEngine)
/-- The chain down to the game on fresh blocks. -/
def freshBlocks := (tableless F C).comp toInner
/-- The reduction to ring-LWE under the opening key. -/
def opening := (central F C).comp Graupel.Release.toOpening
/-- The reduction to circular security. -/
def circular := (central F C).comp Graupel.Release.toCircular
/-- The reduction to the generator. -/
def generator := (tableless F C).comp (Graupel.Release.toBlocks caps engine)
/-- The reduction to module-LWE for lock secret `m`. -/
def lock (m : Fin 5) := ((freshBlocks F C).comp (Graupel.Release.toLock caps engine)).comp (Lock.reduction (Sign.setup caps engine) m)
/-- The key-only forger against ML-DSA-65. -/
def forger := (freshBlocks F C).comp (LastMessage.toForger caps engine)
set_option exponentiation.threshold 600 in
/-- The layers give the advantages that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  outer F C A = collision F ((toCollision F C).run A ()) +
    max 0 ((kems L kem true).chance ((capsules F C).run A) - (kems L kem false).chance ((capsules F C).run A)) +
    ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((prf F C level).run A ()) ∧
  machinery F C A = advantage openingLwe ((opening F C).run A ()) +
    advantage Graupel.circular ((circular F C).run A ()) + advantage Graupel.generator ((generator F C).run A ()) +
    ∑ m, advantage lockLwe ((lock F C m).run A ()) ∧
  core F C A = World.rom.nma65 true ((forger F C).run A)

/-! ## The counts -/
/-- For an adversary with at most qH calls of oracles and M messages: the reduction to ML-KEM makes at most 2 ^ 9 (M + 2)
calls, and each reduction to the PRF at most 2 ^ 14 (M + 2). The others ask as in the claim on signing. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F) (qH M : ℕ),
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  (∀ x, Asks ((capsules F C).run A x) (2 ^ 9 * (M + 2))) ∧
  (∀ level, Asks ((prf F C level).run A ()) (2 ^ 14 * (M + 2))) ∧
  Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
  Asks ((generator F C).run A ()) (2 ^ 64) ∧ (∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((forger F C).run A x) (qH + 2 ^ 23 * (M + 2))
/-- For an adversary with q calls in superposition in d layers, h classical oracle calls and M messages, a quantum program
stands for each reduction. It makes at most k oracle calls for each call in superposition, 2 ^ 23 (M + 2) + k h classical
oracle calls, and m classical calls to its problem. The usual model doubles k. The mark o says whether calls to the
problem count as oracle calls, which holds for the forger alone. At most one of the forger's two calls goes to the hash
of FIPS 204. -/
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C
  (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (P : Layer (Given F) (Moves F) (Forgery (types L kem.EK)) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts P (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toCollision F C) false 1 0 ∧ Row (capsules F C) false 1 (2 ^ 9 * (M + 2)) ∧
  (∀ level, Row (prf F C level) false 1 (2 ^ 14 * (M + 2))) ∧ Row (opening F C) false 2 1 ∧
  Row (circular F C) false 2 1 ∧ Row (generator F C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0

/-! ## Standard problems in place of two terms, as in Release.Corollaries -/
/-- The terms on the opening key, circular security and the lock, which stay. -/
def staying (A : Adversary F) : ℝ := advantage openingLwe ((opening F C).run A ()) + advantage Graupel.circular ((circular F C).run A ()) +
  ∑ m, advantage lockLwe ((lock F C m).run A ())
/-- The classical bound, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (A : Adversary F) (qH M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  forge F C A ≤ bound (calls qH M) ε (outer F C A) (staying F C A + x ((generator F C).run A ())) (2 ^ (1.21 : ℝ) * y ((forger F C).run A))
/-- The same for the quantum bound. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
    (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  forge F C A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C A) (staying F C A + x ((generator F C).run A ()))
    (2 ^ (1.21 : ℝ) * y ((forger F C).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the quantum programs that have the chances which the bounds name. The terms of
outer on ML-KEM and on the PRF are the advantages of the programs of Lifted. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (M : ℕ), let own := 2 ^ 23 * (M + 2)
  (∀ (A : Adversary F) qH, (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
    Standard.Few (forger F C) (generator F C) A (qH + own)) ∧
  ∀ (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) q d h, B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → Standard.Solved (forger F C) (generator F C) B q d (own + 2 * h) ∧ ∀ a,
    let many (real : Bool) := Standard.wins (kems L kem real) (capsules F C) false B a (own + 1 * h) (2 ^ 9 * (M + 2))
    let keyed (level : ℕ) (real : Bool) := Standard.wins (prfs F real) (prf F C level) false B a (own + 1 * h) (2 ^ 14 * (M + 2))
    outer F C B.shadow = collision F ((toCollision F C).run B.shadow ()) + max 0 (many true - many false) +
      ∑ level ∈ {1, 2, 4, 5, 6}, |keyed level true - keyed level false|
end Graupel.Reshare.Release.Solver
