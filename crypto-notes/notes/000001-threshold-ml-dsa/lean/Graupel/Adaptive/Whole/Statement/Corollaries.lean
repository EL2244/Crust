import Graupel.Adaptive.Whole.Statement.Solvers
import Graupel.KeySeed.Statement
import Graupel.Statement.StrongCorollaries
/-! # Graupel under adaptive corruption: the bounds with two terms replaced

The generator's term stays or gives way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays, or
gives way to MLWE and SelfTargetMSIS, or to EUF-CMA of a stock signer on ideal draws. SelfTargetMSIS is the form with two
calls of the hash, and StandardSolvers prices the step to the published form. At the two later counts the factor 2 ^ 1.21
falls on that whole term, where proofs/adaptive-graupel.md has it on SelfTargetMSIS alone. The other terms stay, and the game, the
premise and the limits are those of Claim. Each solver of LWE takes up to 2 ^ 75 samples, and this count is part of the
assumption. The further solvers do the uncounted work that Graupel.Statement.Corollaries names.

Seeded joins the dealer on seeds of Graupel/KeySeed, with the model and the limits that are named there, at the opening and
at the last message. At a release only the quantum bounds join it (Adaptive/Quantum/Statement/StrongMore). -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common Common.Threshold
/-- The three bounds, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop := Always fun _ F T N A ε qH M =>
  let limit (rel : Bool) := bound (calls qH M) ε (advCollision F T N A + calls qH M / 2 ^ 256)
    (advantage openingLwe ((Solver.opening F T N rel).run A ()) + advantage circular ((Solver.circular F T N rel).run A ()) +
      x ((Solver.generator F T N rel).run A ()) + ∑ m, advantage lockLwe ((Solver.lock F T N rel m).run A ()))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * y ((Solver.forger F T N rel).run A))
  forge F T N .opened A ≤ limit false ∧ forge F T N .answered A ≤ limit true ∧ forgeUnreleased F T N A ≤ limit true
/-- Each choice of the two terms, and the stock signer. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, with four calls of the hash more than the key-only forger makes. -/
def StandardSolvers : Prop := Always fun _ F T N A _ qH M =>
  ∀ rel, Standard.Few (Solver.forger F T N rel) (Solver.generator F T N rel) A (qH + 2 ^ 29 * (M + 1) + 4)
open KeySeed in
/-- The game goes on from the dealer's keys by rest. With at most D seeds and qS calls of the two oracles of the expansion,
the bounds at the opening and at the last message hold with the added loss. -/
def Seeded : Prop := ∀ (E : Evaluator) (F : Primitives E) T N, let up (z : Oracle) := call (R := Query.Ans) (.inl z)
  ∃ rest, (scheme F T N).setup = keyGen.via up >>= rest ∧ ∀ (A : Searcher _ _ _) ε qH qS M D, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε →
    E.Correct ε → Bounded F T N (unseeded A) qH M → (∀ i, Law.Calls Sum.isRight (A i) qS) →
    let chance (m : Moment) := (ofModel (model F T N) Query.law up rest ∅ ((model F T N).forged 4 (Unsigned F T N m))).seeded D A
    chance .opened ≤ limit F T N (unseeded A) false ε qH M + loss qS D ∧ chance .answered ≤ limit F T N (unseeded A) true ε qH M + loss qS D
end Graupel.Adaptive
