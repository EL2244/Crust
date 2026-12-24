import Graupel.Statement.IdealKeygen.Costs
import Graupel.Statement.IdealKeygen.Seeds
/-! # Graupel after the ideal key generation: the bounds for a seed of the table that depends on ρ

The claims join Seeds to the bounds of Claim, at a true release and by answered attempts, with the real PRF. These bounds are
coarser than those of proofs/graupel-keygen.md. They hold for evaluators that do not read the seed of the table, under the premises and limits
of Claim, where ε is measured on uniform and independent seeds. All seven terms are those of an adversary that draws the seed
from its law given ρ. This law is no program, so the terms have content only where it is code. Neither this draw nor one hash
of the changed table for each change that the adversary names is counted. For a quantum adversary B the terms are those of a
named quantum program on the registers of B, which answers each call in superposition by one call. Here ρ is uniform, and the
adversary is shown ρ and the seed. Written shows the whole coin, pays the distance of ρ from uniform, and has random functions
and the count at the first online round. No claim here puts standard problems in place of two terms. -/
noncomputable section
namespace Graupel.IdealKeygen.Tied
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Opens Test)
variable (seeds : Key → PMF Key) {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- A quantum adversary with the input I. -/
abbrev Attacker (I : Type) := Quantum.Attacker I (Call F T N) (Reply F T N) (Forgery types)
/-- The view with the seed s in place of that of the table. -/
def reseen (s : Key) (y : Given E) : Given E :=
  (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table })
/-- The quantum form of reseeded. It draws the seed and runs B once, on the registers of B, under exchange. -/
def quantum (B : Attacker F T N (Given E)) : Attacker F T N (Given E) := ⟨B.S, B.start, fun y =>
  .draw (seeds y.1.ρ) fun s => (B.tree (reseen s y)).serve (exchange F T N s y.1) (fun f _ => pure f) 0⟩
/-- The tests for a true release and for answered attempts. -/
def tests (E : Evaluator) : Set (Test E) := {Opens, fun _ _ _ _ _ => True}
/-- The classical bound of Claim, on the terms of the adversary that draws the seed itself. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) seeds (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) → let A' := reseeded seeds F T N A
  ∀ test ∈ tests E, forgeTied seeds F T N C test A ≤ bound (calls qH M) ε (outer F T N C A') (machinery F T N C A') (core F T N C A')
/-- The quantum bound of Claim, on the terms of the quantum program that draws the seed itself. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) seeds
  (B : Attacker F T N (Given E)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let A' : Adversary F T N := (quantum seeds F T N B).shadow
  ∀ test ∈ tests E, forgeTied seeds F T N C test B.shadow ≤
    quantumBound (d * q + calls (q + h) M) ε (outer F T N C A') (machinery F T N C A') (core F T N C A')
/-- The quantum program keeps the counts of B, and it plays reseeded. -/
def Keeps : Prop := ∀ (E : Evaluator) (F : Primitives E) T N seeds (B : Attacker F T N (Given E)) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let B' := quantum seeds F T N B
  B'.Caps (isOracle F T N) 1 q d h ∧ (∀ x, Law.Calls (!isOracle F T N ·) (B'.shadow x) M) ∧
    ∀ x, Alike (B'.shadow x) (reseeded seeds F T N B.shadow x)
/-- Each solver in the quantum bound is a named quantum program on the registers of B, with the counts of Solver.Lifted. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C seeds (B : Attacker F T N (Given E)) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let B' := quantum seeds F T N B
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Reply F T N) (Forgery types) I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B' a k q d (2 ^ 23 * (M + 2) + k * h) m
  Row (toPrf F T N C) false 1 (2 ^ 14 * (M + 2)) ∧ Row (toCollision F T N C) false 1 0 ∧ Row (Solver.opening F T N C) false 2 1 ∧
  Row (Solver.circular F T N C) false 2 1 ∧ Row (Solver.generator F T N C) false 2 (2 ^ 64) ∧
  (∀ m, Row (Solver.lock F T N C m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (Solver.forger F T N C) true 2 0 ∧
  ∀ a n m, (capped (served (Solver.forger F T N C) B') (fun _ => true) a n m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0
end Graupel.IdealKeygen.Tied
