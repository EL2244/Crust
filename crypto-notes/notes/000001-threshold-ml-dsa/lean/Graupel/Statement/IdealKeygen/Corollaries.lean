import Graupel.Statement.IdealKeygen.Costs
import Graupel.Statement.StrongCorollaries
/-! # Graupel after the ideal key generation: the bounds with two terms replaced

These are the claims of Tamper.Corollaries for this game, at a true release, with their limits. The generator's term stays or
gives way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays, or gives way to MLWE and
SelfTargetMSIS, or, for classical adversaries, to EUF-CMA of a stock signer on ideal draws. The factor 2 ^ 1.21 falls on that
whole term. Five terms stay, with ε, and four of them draw from the adversary's sampler (Claim). Corollaries and StandardSolvers name the work that no claim counts. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- The terms on the opening key, circular security and the lock. -/
def staying : ℝ := advantage openingLwe ((Solver.opening F T N C).run A ()) + advantage circular ((Solver.circular F T N C).run A ()) +
  ∑ m, advantage lockLwe ((Solver.lock F T N C m).run A ())
/-- The classical bound, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T →
  0 ≤ ε → Correct E ε → (∀ i, Law.Calls (isOracle F T N) (A i) qH ∧ Law.Calls (!isOracle F T N ·) (A i) M) →
  forge F T N C Opens A ≤ bound (calls qH M) ε (outer F T N C A) (staying F T N C A + x ((Solver.generator F T N C).run A ()))
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A))
/-- The same for the quantum bound. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε →
  Correct E ε → B.Caps (isOracle F T N) 1 q d h → (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M) → let A : Adversary F T N := B.shadow
  forge F T N C Opens A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F T N C A)
    (staying F T N C A + x ((Solver.generator F T N C).run A ())) (2 ^ (1.21 : ℝ) * y ((Solver.forger F T N C).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the quantum programs that have the chances which the bounds name. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (M : ℕ), let own := 2 ^ 23 * (M + 2)
  (∀ (A : Adversary F T N) qH, (∀ i, Law.Calls (isOracle F T N) (A i) qH ∧ Law.Calls (!isOracle F T N ·) (A i) M) →
    Standard.Few (Solver.forger F T N C) (Solver.generator F T N C) A (qH + own)) ∧
  ∀ (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) q d h, B.Caps (isOracle F T N) 1 q d h →
    (∀ i, Law.Calls (!isOracle F T N ·) (B.shadow i) M) → Standard.Solved (Solver.forger F T N C) (Solver.generator F T N C) B q d (own + 2 * h)
end Graupel.IdealKeygen
