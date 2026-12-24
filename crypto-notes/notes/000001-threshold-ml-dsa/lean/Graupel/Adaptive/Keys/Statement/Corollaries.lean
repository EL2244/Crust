import Graupel.Adaptive.Keys.Statement.Clear
import Graupel.Adaptive.Keys.Statement.Costs
import Graupel.Adaptive.Whole.Statement.Corollaries
/-! # Graupel under adaptive corruption, after influenced keys and in the clear: the bounds with two terms replaced

These are the replacements of Adaptive.Whole.Statement.Corollaries, with their limits. The generator's term stays or gives
way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays, or gives way to MLWE and
SelfTargetMSIS, or to EUF-CMA of a stock signer on ideal draws. After the opening the factor 2 ^ 1.21 falls on that whole
term. The other terms, the games and the premises are those of Claim and Clear. -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Common Common.Threshold
open Graupel.Tamper.Release (Answered Opens Clear)
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ)
/-- The five bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def BoundsWith {S : Source} (D : Drift S) (table : Bool → Caller S → ℝ) (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) ε qH M,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  let limit (rel : Bool) (ε : ℝ) := bound (calls qH M) ε (advCollision F T N A + calls qH M / 2 ^ 256)
    (table rel (central F T N A) + x ((Solver.generator D F T N rel).run A ()) + advLock rel D (central F T N A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger D F T N rel).run A))
  forge S F T N .opened A ≤ limit false ε ∧ forge S F T N .answered A ≤ limit true ε ∧ forgeBy S F T N Answered A ≤ limit true ε ∧
    forgeBy S F T N Opens A ≤ limit true ε ∧ forgeBy S F T N Clear A ≤ limit true (2 * ε)
set_option exponentiation.threshold 500 in
/-- The same for the count in the clear after a dealer whose output is not altered. -/
def ClearWith : Prop := Adaptive.Always fun _ F T N A ε qH M =>
  forgeClear F T N A ≤ bound (calls qH M) (2 * ε) (Adaptive.advCollision F T N A + calls qH M / 2 ^ 256)
    (advantage openingLwe ((Adaptive.Solver.opening F T N true).run A ()) + advantage circular ((Adaptive.Solver.circular F T N true).run A ()) +
      x ((Adaptive.Solver.generator F T N true).run A ()) + ∑ m, advantage lockLwe ((Adaptive.Solver.lock F T N true m).run A ()))
    (2 ^ (1.21 : ℝ) * y ((Adaptive.Solver.forger F T N true).run A))
/-- All three. -/
def AllWith : Prop := BoundsWith x y dealt Dealt.table Tamper.Correct ∧ BoundsWith x y drawn Ideal.table IdealKeygen.Correct ∧ ClearWith x y
/-- Each choice of the two terms, and the stock signer. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, AllWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → AllWith x (advStock passes pre S)
/-- The counts of the further solvers, with four calls of the hash more than the key-only forger makes. -/
def StandardSolvers : Prop := ∀ S (D : Drift S) (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) qH M rel,
  1 ≤ T → T ≤ N → N ≤ 128 → Bounded F T N A qH M →
  Standard.Few (Solver.forger D F T N rel) (Solver.generator D F T N rel) A (qH + 2 ^ 29 * (M + 1) + 4)
end Graupel.Adaptive.After
