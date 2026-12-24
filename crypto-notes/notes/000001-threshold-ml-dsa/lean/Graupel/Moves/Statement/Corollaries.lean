import Graupel.Adaptive.Whole.Statement.Corollaries
import Graupel.Moves.Statement.Costs
/-! # Graupel under adaptive corruption across resharing: the bounds with two terms replaced

These are the replacements of Adaptive.Whole.Statement.Corollaries, with their limits. The generator's term stays or gives
way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays, or gives way to MLWE and
SelfTargetMSIS, or to EUF-CMA of a stock signer on ideal draws. After the opening the factor 2 ^ 1.21 falls on that whole
term. The other terms, the games and the premises are those of Claim. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Common Common.Threshold
open Graupel.Adaptive.After (Drift)
open Graupel.Tamper.Release (Answered Opens Clear)
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith {S : Source} (D : Drift S) (table : Bool → Adaptive.After.Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) ε δ γ qH M n,
  Sized L → 0 ≤ ε → Correct E ε → kem.Fails δ → kem.Spread γ → Bounded F A qH M n →
  let limit (rel : Bool) (ε : ℝ) := bound (Adaptive.calls qH M) ε (advCollision F A + advKem F A δ γ n + 3 * Adaptive.calls qH M / 2 ^ 257)
    (table rel (central F A) + x ((Solver.generator D F rel).run A ()) + Adaptive.After.advLock rel D (central F A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F rel).run A))
  forge F S .opened A ≤ limit false ε ∧ forge F S .answered A ≤ limit true ε ∧ forgeBy F S Answered A ≤ limit true ε ∧
    forgeBy F S Opens A ≤ limit true ε ∧ forgeBy F S Clear A ≤ limit true (2 * ε)
/-- After both sources. -/
def BothWith : Prop := BoundsWith x y Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct ∧
  BoundsWith x y Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
/-- Each choice of the two terms, and the stock signer. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, BothWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → BothWith x (advStock passes pre S)
/-- The counts of the further solvers, with four calls of the hash more than the key-only forger makes. -/
def StandardSolvers : Prop := ∀ S (D : Drift S) (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) qH M n rel,
  Sized L → Bounded F A qH M n → Standard.Few (Solver.forger D F rel) (Solver.generator D F rel) A (qH + 2 ^ 30 * (M + 1) + 4)
end Graupel.Reshare.Moves
