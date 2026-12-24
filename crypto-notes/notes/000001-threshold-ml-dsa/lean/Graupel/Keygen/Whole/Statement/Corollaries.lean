import Graupel.Keygen.Whole.Statement.Claim
import Graupel.Statement.IdealKeygen.Corollaries
/-! # Graupel with no dealer: the bound with two terms replaced, and the calls of the solvers

These are the classical claims of IdealKeygen.Corollaries and IdealKeygen.Costs for the forger that the reduction gives,
with their limits. No claim counts time. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open IdealKeygen (Blind)
/-- The bound, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ T N C loads (E : Evaluator) (F : Primitives E) (ε : ℝ) (A : Adversary T N C loads F) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Blind E → IdealKeygen.Correct E ε → Counted T N C loads F A qH M →
  let B := untied T N C loads F A
  forge T N C loads F A ≤ checks (qH + M) + price (bound (calls (qH + 3 * M) (M + 1)) ε (IdealKeygen.outer F T N C B)
    (IdealKeygen.staying F T N C B + x ((IdealKeygen.Solver.generator F T N C).run B ()))
    (2 ^ (1.21 : ℝ) * y ((IdealKeygen.Solver.forger F T N C).run B)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The calls of each solver to its problem. -/
def Solvers : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) (A : Adversary T N C loads F) (qH M : ℕ),
  Counted T N C loads F A qH M → let B := untied T N C loads F A; let n := qH + 3 * M + 2 ^ 23 * (M + 3)
  Asks ((IdealKeygen.toPrf F T N C).run B ()) (2 ^ 14 * (M + 3)) ∧
  Asks (IdealKeygen.toOpening.run (IdealKeygen.central F T N C B) ()) 1 ∧
  Asks (IdealKeygen.toCircular.run (IdealKeygen.central F T N C B) ()) 1 ∧
  Asks (IdealKeygen.toBlocks.run (IdealKeygen.tableless F T N C B) ()) (2 ^ 64) ∧
  (∀ m, Asks ((Lock.reduction (Proof.Sign.setup caps engine) m).run
    (IdealKeygen.toLock.run (IdealKeygen.freshBlocks F T N C B)) ()) (2 ^ 60 * 768 * 64)) ∧
  (∀ x, Asks (IdealKeygen.toForger.run (IdealKeygen.freshBlocks F T N C B) x) n) ∧
  Standard.Few (IdealKeygen.Solver.forger F T N C) (IdealKeygen.Solver.generator F T N C) B n
end Graupel.Keygen.Whole
