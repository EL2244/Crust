import Graupel.Statement.Release.Costs
import Graupel.Statement.StrongCorollaries
/-! # Graupel: the bounds at a true release with two terms replaced

These are the claims of Corollaries and StandardSolvers for the count at a true release. The generator's term stays or
gives way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays, or gives way to MLWE and
SelfTargetMSIS with two calls of the hash, or, for classical adversaries, to EUF-CMA of the stock signer. The factor
2 ^ 1.21 falls on that whole term, so on MLWE too, where Theorem 1 of proofs/graupel.md has it on SelfTargetMSIS alone. The terms on
the PRF, the hash, ring-LWE under the opening key, circular security and the lock's problem stay, with ε. The further
solvers have the counts and the uncounted work that StandardSolvers describes. -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold

/-- The classical bound, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N C A ≤ bound (calls qH M) ε (advPrf F T N C A + advCollision F T N C A)
    (advOpening F T N C A + advCircular F T N C A + x ((Solver.generator F T N C).run A ()) + advLock F T N C A)
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A))
/-- The same for the quantum bound. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumAdversary F T N) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
  (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N C A ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A + advCollision F T N C A)
    (advOpening F T N C A + advCircular F T N C A + x ((Solver.generator F T N C).run A ()) + advLock F T N C A)
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the quantum programs that have the chances which the bounds name. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (M : ℕ), let own := 2 ^ 23 * (M + 2)
  (∀ (A : Adversary F T N) qH, Bounded F T N A qH M →
    Standard.Few (Solver.forger F T N C) (Solver.generator F T N C) A (qH + own)) ∧
  ∀ (B : QuantumAdversary F T N) q d h, B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Standard.Solved (Solver.forger F T N C) (Solver.generator F T N C) B q d (own + 2 * h)
end Graupel.Release
