import Graupel.Statement.IdealKeygen.Corollaries
import Graupel.Statement.IdealKeygen.Resharing.Claim
import Graupel.Statement.Resharing.ReleaseClear
/-! # Graupel across resharing after the ideal key generation: the calls of the reductions, and standard problems

Lean counts calls, and no gates, time or memory. The counts are those of Resharing.ReleaseCosts, and the work that lies
outside them is that of Resharing.ReleaseCosts and of IdealKeygen.Costs. At the choice, the reductions to the hash, to ML-KEM
(each one for a single capsule too), to the PRF, to ring-LWE under the opening key and to circular security draw from the
sampler that the adversary names. The sampler is a law here and no program, so these terms have content only where the
sampler is code. The terms on the PRF are under up to 2 ^ 40 keys, which no claim takes down to one.

The step to IND-CCA with one capsule has the premises, the price and the limits of Resharing.FromCca. The cap that is proved
is 2 ^ 32 capsules for each honest member of the line. At δ = 2 ^ (-174.8) failures move the floor 2 ^ (-130.97) to
2 ^ (-130.87) at 256 members and to 2 ^ (-129.88) at 32 committees of 128. At 2 ^ 22 such committees there are 2 ^ 61 terms
and failures add 2 ^ (-113.8), where proofs/graupel-keygen.md has 2 ^ 38 and 2 ^ (-136.8) (computed). -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Correct)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))
namespace Solver

/-! ## The reductions as single layers -/
/-- The reductions to ML-KEM, and to the PRF under the keys of one level. -/
def capsules := (toStores F C).comp (toKem F C)
def prf (level : ℕ) := (toStores F C).comp (toPrf F C level)
/-- The chains down to the ideal signer, to the game with a uniform table and to the game with fresh blocks. -/
def central := ((((toWide F C).comp (control F C)).comp (toHanded F C)).comp (toHeld E C)).comp (toSign E C)
def tableless := (central F C).comp IdealKeygen.toCore
def freshBlocks := (tableless F C).comp IdealKeygen.toInner
/-- The solvers of ring-LWE under the opening key, of circular security, of the generator and of the lock's problem. -/
def opening := (central F C).comp IdealKeygen.toOpening
def circular := (central F C).comp IdealKeygen.toCircular
def generator := (tableless F C).comp IdealKeygen.toBlocks
def lock (m : Fin 5) := ((freshBlocks F C).comp IdealKeygen.toLock).comp (Lock.reduction (Proof.Sign.setup caps engine) m)
/-- The key-only forger. -/
def forger := (freshBlocks F C).comp IdealKeygen.toForger
set_option exponentiation.threshold 600 in
/-- The layers give the terms that the bounds name. -/
def Named : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  outer F C A = collision F ((toCollision F C).run A ()) +
    max 0 ((kems L kem true).chance ((capsules F C).run A) - (kems L kem false).chance ((capsules F C).run A)) +
    ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((prf F C level).run A ()) ∧
  machinery F C A = advantage IdealKeygen.openingLwe ((opening F C).run A ()) +
    advantage IdealKeygen.circular ((circular F C).run A ()) + advantage Graupel.generator ((generator F C).run A ()) +
    ∑ m, advantage lockLwe ((lock F C m).run A ()) ∧
  core F C A = 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((forger F C).run A)

/-! ## The counts -/
/-- The calls of each reduction to its problem, for an adversary with at most qH calls of oracles and M messages. -/
def Costs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F) (qH M : ℕ),
  Bounded F A qH M → (∀ x, Asks ((capsules F C).run A x) (2 ^ 9 * (M + 2))) ∧
  (∀ level, Asks ((prf F C level).run A ()) (2 ^ 14 * (M + 2))) ∧
  Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
  Asks ((generator F C).run A ()) (2 ^ 64) ∧ (∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  ∀ x, Asks ((forger F C).run A x) (qH + 2 ^ 23 * (M + 2))
/-- The counts of each reduction as a quantum program, in the form of the claim of the same name in Resharing.ReleaseCosts. -/
def Lifted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (B : Attacker F) (q d h M : ℕ),
  B.Caps (isOracle F) 1 q d h → (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) →
  let Row {I Q α : Type} {R : Q → Type} (P : Layer (Given F) (Reply F) (Forgery (types L kem.EK)) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts P (fun _ => o) B a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toCollision F C) false 1 0 ∧ Row (capsules F C) false 1 (2 ^ 9 * (M + 2)) ∧
  (∀ level, Row (prf F C level) false 1 (2 ^ 14 * (M + 2))) ∧ Row (opening F C) false 2 1 ∧
  Row (circular F C) false 2 1 ∧ Row (generator F C) false 2 (2 ^ 64) ∧
  (∀ m, Row (lock F C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forger F C) true 2 0 ∧
  ∀ a n m, (capped (Proof.Solver.served (forger F C) B) (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0

/-! ## Standard problems in place of two terms, as in IdealKeygen.Corollaries -/
/-- The terms on the opening key, circular security and the lock, which stay. -/
def staying (A : Adversary F) : ℝ := advantage IdealKeygen.openingLwe ((opening F C).run A ()) +
  advantage IdealKeygen.circular ((circular F C).run A ()) + ∑ m, advantage lockLwe ((lock F C m).run A ())
/-- The classical bound, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (A : Adversary F) (qH M : ℕ),
  Fits C → 0 ≤ ε → Correct E ε → Bounded F A qH M → forge F C Opens A ≤
    bound (calls qH M) ε (outer F C A) (staying F C A + x ((generator F C).run A ())) (2 ^ (1.21 : ℝ) * y ((forger F C).run A))
/-- The same for the quantum bound. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (B : Attacker F) (q d h M : ℕ),
  Fits C → 0 ≤ ε → Correct E ε → B.Caps (isOracle F) 1 q d h → (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  forge F C Opens A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C A) (staying F C A + x ((generator F C).run A ()))
    (2 ^ (1.21 : ℝ) * y ((forger F C).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the quantum programs that have the chances which the bounds name. The terms of
outer on ML-KEM and on the PRF are the advantages of the programs of Lifted. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (M : ℕ), let own := 2 ^ 23 * (M + 2)
  (∀ (A : Adversary F) qH, Bounded F A qH M → Standard.Few (forger F C) (generator F C) A (qH + own)) ∧
  ∀ (B : Attacker F) q d h, B.Caps (isOracle F) 1 q d h → (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) →
    Standard.Solved (forger F C) (generator F C) B q d (own + 2 * h) ∧ ∀ a,
    let many (real : Bool) := Standard.wins (kems L kem real) (capsules F C) false B a (own + 1 * h) (2 ^ 9 * (M + 2))
    let keyed (level : ℕ) (real : Bool) := Standard.wins (prfs F real) (prf F C level) false B a (own + 1 * h) (2 ^ 14 * (M + 2))
    outer F C B.shadow = collision F ((toCollision F C).run B.shadow ()) + max 0 (many true - many false) +
      ∑ level ∈ {1, 2, 4, 5, 6}, |keyed level true - keyed level false|
end Solver

/-! ## One capsule -/
variable (A : Adversary F)
/-- The reduction to ML-KEM with many capsules, which outer names. -/
def kemCaller := (toKem F C).run (caller F C A)
/-- It asks for at most cap s capsules for the machine s. -/
def Keeps (cap : Seat L → ℕ) : Prop := ∀ x s, Law.Calls (KemCall.toward s) (kemCaller F C A x) (cap s)
/-- The terms of outer, with the sum over single capsules in the place of the term on ML-KEM. -/
def outerCca (ρ : Rates kem) (cap : Seat L → ℕ) : ℝ := collision F ((toCollision F C).run A ()) +
  rungs (kemCaller F C A) cap (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run (caller F C A) ())
/-- The cap most C is always kept, and for each cap that is kept the sum may stand for outer in each bound. -/
def FromCca : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  Keeps F C A (most C) ∧ ∀ ρ cap, Keeps F C A cap → outer F C A ≤ outerCca F C A ρ cap ∧ ∀ n ε m c,
    bound n ε (outer F C A) m c ≤ bound n ε (outerCca F C A ρ cap) m c ∧
    quantumBound n ε (outer F C A) m c ≤ quantumBound n ε (outerCca F C A ρ cap) m c
/-- The reduction to IND-CCA with one capsule: the machine s and capsule number j for it. -/
def cca (s : Seat L) (j : ℕ) := (toStores F C).comp ((toKem F C).comp (toCca s j))
/-- The counts of capsules, of decapsulations and of keys, and the solvers for one capsule, as in Resharing.ReleaseClear. -/
def Rows : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C,
  (∀ A : Adversary F, (∀ x, Law.Calls (· matches .enc _) (kemCaller F C A x) (2 ^ 40) ∧
      Law.Calls (· matches .dec ..) (kemCaller F C A x) (2 ^ 40)) ∧
    (∀ level, Reshare.Solver.Names Prod.fst ((Solver.prf F C level).run A ()) ∅ (Reshare.Solver.keysAt L level)) ∧
    ∀ s j, (cca F C s j).run A = (toCca s j).run (kemCaller F C A) ∧ ∀ x, Asks ((cca F C s j).run A x) (2 ^ 40)) ∧
  ∀ (B : Attacker F) (q d h M : ℕ) s j, B.Caps (isOracle F) 1 q d h → (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) →
    ∀ a, Lifts (cca F C s j) (fun _ => false) B a 1 q d (2 ^ 23 * (M + 2) + 1 * h) (2 ^ 40)
end Graupel.Reshare.AfterKeygen
