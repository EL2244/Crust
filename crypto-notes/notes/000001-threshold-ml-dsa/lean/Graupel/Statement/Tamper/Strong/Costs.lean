import Graupel.Statement.StrongCorollaries
import Graupel.Statement.Tamper.Release.Costs
import Graupel.Statement.Tamper.Strong.Claim
/-! # Graupel after a tampered key generation: the reductions for the strong form by points

Lean counts calls, and no gates, time or memory. The counts are those of Strong.Release.Costs for the form by points, and the
change counts as a message. The work that no claim counts is that of Strong.Release.Costs and of Tamper.Release.Costs. The
reduction to MSIS plays the game once, with the change, and it keeps a record that it does not read.

In the corollaries the generator's term stays or gives way to 60 terms on LWE modulo 769, which is no usual instance.
Key-only forgery stays, or gives way to MLWE and SelfTargetMSIS, or, for classical adversaries, to EUF-CMA of a stock signer
on ideal draws plus 2 ^ (-199). That forger asks for 2 ^ 38 signatures and solves linear programs in time that no claim
counts. The factor 2 ^ 1.21 falls on that whole term, and MSIS stands beside it. The corollaries count on the ciphertexts.
By InClear and Wider in Claim they reach the count in the clear at ε more, and the count by answered attempts. -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ)

namespace Solver
/-! ## The reductions as single layers -/
/-- The first layers, and the solver of MSIS. -/
def front := (sifting E (hash F T N) n).comp (packing E (hash F T N) n)
def msis := (sifting E (hash F T N) n).comp ((course F T N C Opens).toMsis C n)
/-- The reduction to the PRF, and the search for a collision of the hash. -/
def keyed := (front F T N n).comp (toPrf F T N C)
def collision := (front F T N n).comp (toCollision F T N C)
/-- Down to the game with one ideal signer, then with a uniform table, and then with fresh blocks. -/
def central := (((((front F T N n).comp (toWide F T N C)).comp (control F T N C)).comp (toHanded F T N C)).comp
  (toHeld E T N C)).comp (Release.toSign E T N C)
def tableless := (central F T N C n).comp toCore
def freshBlocks := (tableless F T N C n).comp toInner
/-- The solvers of ring-LWE under the opening key, circular security, the generator and the lock's problem for secret m. -/
def opening := (central F T N C n).comp toOpening
def circular := (central F T N C n).comp toCircular
def generator := (tableless F T N C n).comp (toBlocks moving)
def lock (m : Fin 5) := ((freshBlocks F T N C n).comp (toLock moving)).comp (Lock.reduction (Proof.Sign.setup caps engine) m)
/-- The key-only forger. -/
def forger := (freshBlocks F T N C n).comp (toForger Near.real)
end Solver

set_option exponentiation.threshold 600 in
/-- The terms with x in place of the generator's term and y in place of the forger's chance, under a bound f. -/
def replaced (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Lister F T N) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  World.rom.msis65 ((Solver.msis F T N C n).run A) +
    f (advantage (prf F) ((Solver.keyed F T N C n).run A ()) + Graupel.collision F ((Solver.collision F T N C n).run A ()))
      (advantage openingLwe ((Solver.opening F T N C n).run A ()) + advantage Graupel.circular ((Solver.circular F T N C n).run A ()) +
        x ((Solver.generator F T N C n).run A ()) + ∑ m, advantage lockLwe ((Solver.lock F T N C n m).run A ()))
      (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C n).run A))
/-- The layers give the terms that the bounds name. -/
def Names : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C n (A : Lister F T N) f,
  terms F T N C n A f = replaced F T N C n (advantage Graupel.generator) (World.rom.nma65 true) A f
/-- The calls of each reduction to its problem, for an adversary with at most qH calls of oracles and M messages, and the
counts of the further solvers. The reduction to MSIS does not call its problem's hash. -/
def Costs : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C n (A : Lister F T N) (qH M : ℕ),
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) → let k := qH + (2 ^ 23 * (M + 2) + 22 * n)
  (∀ x, Asks ((Solver.msis F T N C n).run A x) 0) ∧ Asks ((Solver.keyed F T N C n).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks ((Solver.opening F T N C n).run A ()) 1 ∧ Asks ((Solver.circular F T N C n).run A ()) 1 ∧
  Asks ((Solver.generator F T N C n).run A ()) (2 ^ 64) ∧ (∀ m, Asks ((Solver.lock F T N C n m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  (∀ x, Asks ((Solver.forger F T N C n).run A x) k) ∧ Standard.Few (Solver.forger F T N C n) (Solver.generator F T N C n) A k
/-- The counts of each reduction as a quantum program, in the form of Rows in Strong.Release.Costs. -/
def Lifted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C n (B : QuantumLister F T N) (q d h M : ℕ),
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let own := 2 ^ 23 * (M + 2) + 22 * n
  let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (Named (Moves F T N) Change) Many I R α) (o : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => o) B a k q d (own + k * h) m
  Row (Solver.msis F T N C n) false 1 0 ∧ Row (Solver.keyed F T N C n) false 1 (2 ^ 14 * (M + 2)) ∧ Row (Solver.collision F T N C n) false 1 0 ∧
  Row (Solver.opening F T N C n) false 2 1 ∧ Row (Solver.circular F T N C n) false 2 1 ∧
  Row (Solver.generator F T N C n) false 2 (2 ^ 64) ∧ (∀ m, Row (Solver.lock F T N C n m) false 2 (2 ^ 60 * 768 * 64)) ∧
  Row (Solver.forger F T N C n) true 2 0 ∧
  (∀ a k m, (capped (Proof.Solver.served (Solver.forger F T N C n) B) (fun _ => true) a k m).Meets (fun _ => false)
    (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (Solver.forger F T N C n) (Solver.generator F T N C n) B q d (own + 2 * h)

/-! ## The bounds with two terms replaced -/
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
def UnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Lister F T N)
  (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε →
  (∀ i, Law.Calls (isOracle F T N) (A i) qH ∧ Law.Calls (!isOracle F T N ·) (A i) M ∧ Leaves (·.2.2.length ≤ n) (A i)) →
  forge F T N C Opens A ≤ replaced F T N C n x y A (bound (calls (qH + 11 * n) M) ε)
def QuantumUnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumLister F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → B.Caps (isOracle F T N) 1 q d h →
  (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow i)) →
  forge F T N C Opens B.shadow ≤ replaced F T N C n x y B.shadow (quantumBound (d * q + calls (q + (h + 11 * n)) M) ε)
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
end Graupel.Tamper.Strong
