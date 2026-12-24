import Graupel.Reshare.Strong.Statement.Front
import Graupel.Statement.Resharing.ReleaseClear
/-! # Graupel across resharing: the terms of the bounds by points, and the counts of their solvers

Each term is the advantage of one composed layer, which runs the adversary once. Both games of this folder have the same list
of solvers, so the terms and the counts are written once.

Lean counts calls, and no gates, time or memory. The work that no claim counts is that of Resharing.ReleaseCosts and of
Strong.Release.Costs, and after the ideal key generation also that of IdealKeygen.Resharing.Costs and Tamper.Costs. There the
test on the errors is written as a search, which Tamper.Premise.NoSearch removes, and the solver of MSIS for ideal links
decides this test too. The solver of MSIS and the reductions to ML-KEM and to the PRF keep the record. The verdict of the last
two computes the picked points again, with up to 8,960 calls of their own oracles for each step in the log, which Lifted
counts. It also scans the log and the record at each answer of step W2, to find the request, the bodies, the released attempts
and the key's line (read, not proved). These scans are quadratic in the number of messages as written, and the three searches
over pairs of signatures in Front are quadratic in the length of the list. Both are near linear with an index and sorting. The
usual quantum model doubles the calls that a routine makes. The terms on the PRF are under up to 2 ^ 40 keys, which no claim
takes down to one. The step to IND-CCA with one capsule has the premises, the price and the limits of Resharing.FromCca. -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Game Nothing)
open Graupel.Proof.Solver (Lifts capped served)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q : Type} {R : Q → Type}

variable (F R)
/-- An adversary that lists signatures, a quantum program of this kind, and a layer around such an adversary. -/
abbrev Lister := Given F → Prog Q R (Many L kem.EK)
abbrev QuantumLister := Quantum.Attacker (Given F) Q R (Many L kem.EK)
abbrev Solver (I : Type) {Q' : Type} (R' : Q' → Type) (β : Type) := Layer (Given F) R (Many L kem.EK) I R' β
/-- The solvers of MSIS, of the hash, of the two problems on the table, of the generator and of the lock's problem for each
secret, the key-only forger, and the caller of the key stores. The two problems on the table come with their games. -/
structure Solvers where
  msis : Solver F R (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq)
  collision : Solver F R Unit Nothing (Option (Hashed E L × Hashed E L))
  stores : Solver F R (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool
  opening : Solver F R Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool
  circular : Solver F R Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool
  generator : Solver F R Unit (fun _ : Unit => Streams × PlainBlock) Bool
  lock : Fin 5 → Solver F R Unit (fun _ : Unit => LockSample) Bool
  forger : Solver F R Standard.Instance Standard.Hash (Bytes × Sig)
  openingGame : Bool → Game Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool
  circularGame : Bool → Game Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool
variable {F R} (o : Q → Bool)
/-- A makes at most qH calls of oracles, which o marks, sends at most M messages and lists at most n signatures. -/
def Bounded (A : Lister F R) (qH M n : ℕ) : Prop :=
  ∀ x, Law.Calls o (A x) qH ∧ Law.Calls (!o ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)
/-- B makes q calls in superposition in d layers and h classical calls, sends at most M classical messages and lists at most n
signatures. -/
def QuantumBounded (B : QuantumLister F R) (q d h M n : ℕ) : Prop :=
  B.Caps o 1 q d h ∧ ∀ x, Law.Calls (!o ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)

namespace Solvers
variable (S : Solvers F R) (C : Finset (Seat L)) (A : Lister F R)
/-! ## The terms -/
/-- The reductions to ML-KEM, to the PRF under the keys of one level, and to IND-CCA with capsule number j for the machine s. -/
def capsules := S.stores.comp (toKem F C)
def prf (level : ℕ) := S.stores.comp (toPrf F C level)
def cca (s : Seat L) (j : ℕ) := S.stores.comp ((toKem F C).comp (toCca s j))
/-- The terms on the hash and on the PRF under five kinds of keys, with the term k on ML-KEM. -/
def links (k : ℝ) : ℝ := Reshare.collision F (S.collision.run A ()) + k +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((S.prf C level).run A ())
/-- The same, with the game on many ML-KEM keys and capsules. -/
def outer : ℝ :=
  S.links C A (max 0 ((kems L kem true).chance ((S.capsules C).run A) - (kems L kem false).chance ((S.capsules C).run A)))
/-- The term on MSIS, and under a bound f the term u on links and keys, the terms on the table, the generator and the lock, and
the term for the key with its factor. x prices the solver of the generator, and y the key-only forger. -/
def terms (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (u : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  World.rom.msis65 (S.msis.run A) + f u
    (advantage S.openingGame (S.opening.run A ()) + advantage S.circularGame (S.circular.run A ()) + x (S.generator.run A ()) +
      ∑ m, advantage lockLwe ((S.lock m).run A ()))
    (2 ^ (1.21 : ℝ) * y (S.forger.run A))

/-! ## The counts -/
/-- The calls of each reduction to its problem, and the counts of the further solvers of MLWE, SelfTargetMSIS, LWE and the stock
signer. The reduction to MSIS does not call its problem's hash. -/
def Costs (n : ℕ) : Prop := ∀ (A : Lister F R) (qH M : ℕ), (∀ x, Law.Calls o (A x) qH ∧ Law.Calls (!o ·) (A x) M) →
  let k := qH + (2 ^ 23 * (M + 2) + 22 * n)
  (∀ x, Asks (S.msis.run A x) 0) ∧ (∀ x, Asks ((S.capsules C).run A x) (2 ^ 9 * (M + 2))) ∧
  (∀ level, Asks ((S.prf C level).run A ()) (2 ^ 14 * (M + 2))) ∧ Asks (S.opening.run A ()) 1 ∧ Asks (S.circular.run A ()) 1 ∧
  Asks (S.generator.run A ()) (2 ^ 64) ∧ (∀ m, Asks ((S.lock m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  (∀ x, Asks (S.forger.run A x) k) ∧ Standard.Few S.forger S.generator A k
/-- The counts of each reduction as a quantum program, in the form of Lifted in Resharing.ReleaseCosts, and the quantum programs
that have the chances which the bounds name. -/
def Lifted (n : ℕ) : Prop := ∀ (B : QuantumLister F R) (q d h M : ℕ), B.Caps o 1 q d h → (∀ x, Law.Calls (!o ·) (B.shadow x) M) →
  let own := 2 ^ 23 * (M + 2) + 22 * n
  let Row {I Q' β : Type} {R' : Q' → Type} (P : Solver F R I R' β) (mark : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts P (fun _ => mark) B a k q d (own + k * h) m
  Row S.msis false 1 0 ∧ Row S.collision false 1 0 ∧ Row (S.capsules C) false 1 (2 ^ 9 * (M + 2)) ∧
  (∀ level, Row (S.prf C level) false 1 (2 ^ 14 * (M + 2))) ∧ (∀ s j, Row (S.cca C s j) false 1 (2 ^ 40)) ∧
  Row S.opening false 2 1 ∧ Row S.circular false 2 1 ∧ Row S.generator false 2 (2 ^ 64) ∧
  (∀ m, Row (S.lock m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row S.forger true 2 0 ∧
  (∀ a k m, (capped (Proof.Solver.served S.forger B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved S.forger S.generator B q d (own + 2 * h) ∧
  (∀ a, World.rom.msis65 (S.msis.run B.shadow) = Standard.wins Standard.msis S.msis false B a (own + 1 * h) 0) ∧ ∀ a,
    let many (real : Bool) := Standard.wins (kems L kem real) (S.capsules C) false B a (own + 1 * h) (2 ^ 9 * (M + 2))
    let keyed (level : ℕ) (real : Bool) := Standard.wins (prfs F real) (S.prf C level) false B a (own + 1 * h) (2 ^ 14 * (M + 2))
    S.outer C B.shadow = Reshare.collision F (S.collision.run B.shadow ()) + max 0 (many true - many false) +
      ∑ level ∈ {1, 2, 4, 5, 6}, |keyed level true - keyed level false|

/-! ## One capsule -/
/-- The reduction to ML-KEM asks for at most cap s capsules for the machine s. -/
def Keeps (cap : Seat L → ℕ) : Prop := ∀ x s, Law.Calls (KemCall.toward s) ((S.capsules C).run A x) (cap s)
/-- The cap most C is always kept. For each cap that is kept, the sum over single capsules may stand for the term on ML-KEM in
each bound. The counts of capsules, decapsulations and keys are those of Rows in Resharing.ReleaseClear. -/
def FromCca : Prop := ∀ A : Lister F R, S.Keeps C A (most C) ∧
  (∀ (ρ : Rates kem) cap, S.Keeps C A cap →
    let u := S.links C A (rungs ((S.capsules C).run A) cap (2 ^ 40) (2 ^ 40) ρ.δ ρ.δ' ρ.γ)
    ∀ n ε m c, bound n ε (S.outer C A) m c ≤ bound n ε u m c ∧ quantumBound n ε (S.outer C A) m c ≤ quantumBound n ε u m c) ∧
  (∀ x, Law.Calls (· matches .enc _) ((S.capsules C).run A x) (2 ^ 40) ∧ Law.Calls (· matches .dec ..) ((S.capsules C).run A x) (2 ^ 40)) ∧
  (∀ level, Reshare.Solver.Names Prod.fst ((S.prf C level).run A ()) ∅ (Reshare.Solver.keysAt L level)) ∧
  ∀ s j, (S.cca C s j).run A = (toCca s j).run ((S.capsules C).run A) ∧ ∀ x, Asks ((S.cca C s j).run A x) (2 ^ 40)
end Solvers
end Graupel.Reshare.Strong
