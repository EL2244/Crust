import Graupel.Adaptive.Keys.Statement.Corollaries
import Graupel.Adaptive.Keys.Statement.Hidden
/-! # Graupel under adaptive corruption, with hidden keys: the bounds with two terms replaced

These are the replacements of Corollaries, with their limits, for the game of Hidden. After the opening the factor 2 ^ 1.21
falls on the whole term for the key, where proofs/adaptive-graupel.md has it on SelfTargetMSIS alone. The solvers are those of
Corollaries, so StandardSolvers counts their calls. -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Common Common.Threshold
open Graupel.Tamper.Release (Answered Opens Clear)
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith {S : Source} (D : Drift S) (table : Bool → Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) ε qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  let limit (rel : Bool) (ε : ℝ) := bound (calls qH M) ε (calls qH M / 2 ^ 257)
    (table rel (central F T N A) + x ((Solver.generator D F T N rel).run A ()) + advLock rel D (central F T N A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F T N rel).run A))
  forge S F T N .opened A ≤ limit false ε ∧ forge S F T N .answered A ≤ limit true ε ∧ forgeBy S F T N Answered A ≤ limit true ε ∧
    forgeBy S F T N Opens A ≤ limit true ε ∧ forgeBy S F T N Clear A ≤ limit true (2 * ε)
/-- Each choice of the two terms, and the stock signer. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, BoundsWith x y drawn Ideal.table IdealKeygen.Correct) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → BoundsWith x (advStock passes pre S) drawn Ideal.table IdealKeygen.Correct
end Graupel.Adaptive.After.Hidden
