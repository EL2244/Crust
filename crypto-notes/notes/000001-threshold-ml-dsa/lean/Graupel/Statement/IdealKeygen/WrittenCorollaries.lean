import Graupel.Statement.IdealKeygen.Corollaries
import Graupel.Statement.IdealKeygen.OpenedCorollaries
import Graupel.Statement.IdealKeygen.Written
/-! # Graupel after the ideal key generation: one coin and random functions, with two terms replaced

The bounds of Written hold with the two terms that Corollaries and OpenedCorollaries replace. The limits are those of these two
files and of Written: the evaluator does not read the seed of the table, and all terms have content only where the law of the
coin given ρ is code. At the later counts the factor 2 ^ 1.21 falls on the whole term for the key, so on MLWE too, where Theorem 1 of proofs/graupel.md has it
on SelfTargetMSIS alone. By Written.Keeps, the two claims StandardSolvers count the further solvers. -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common Common.Threshold
open Graupel.IdealKeygen.Tied (Attacker)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : IdealKeygen.Adversary F T N)
/-- The terms on the opening key, circular security and the lock. -/
def Count.staying : Count → ℝ | .opened => Opened.staying F T N C A | _ => IdealKeygen.staying F T N C A
/-- The solver of the generator. -/
def Count.telling : Count → Generator.Blocks.Teller
  | .opened => (Opened.Solver.generator F T N C).run A () | _ => (Solver.generator F T N C).run A ()
/-- The key-only forger, and the factor on its term. -/
def Count.forging : Count → Ladder.KeyOnly .rom | .opened => (Opened.Solver.forger F T N C).run A | _ => (Solver.forger F T N C).run A
def Count.factor : Count → ℝ | .opened => 1 | _ => 2 ^ (1.21 : ℝ)
/-- The classical bound, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) Ω (coin : Coin Ω) (A : Adversary F T N Ω)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  (∀ i, Law.Calls (isOracle F T N) (A i) qH ∧ Law.Calls (!isOracle F T N ·) (A i) M) → let A' := recoined coin F T N A
  forge coin F T N C count A ≤ coin.distance + bound (calls qH M) ε (clash F T N C A')
    (count.staying F T N C A' + x (count.telling F T N C A')) (count.factor * y (count.forging F T N C A'))
/-- The same for the quantum bound. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) Ω (coin : Coin Ω)
  (B : Attacker F T N (Ω × Given E)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  B.Caps (isOracle F T N) 1 q d h → (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M) →
  let A' : IdealKeygen.Adversary F T N := (quantum coin F T N B).shadow
  forge coin F T N C count B.shadow ≤ coin.distance + quantumBound (d * q + calls (q + h) M) ε (clash F T N C A')
    (count.staying F T N C A' + x (count.telling F T N C A')) (count.factor * y (count.forging F T N C A'))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
end Graupel.IdealKeygen.Written
