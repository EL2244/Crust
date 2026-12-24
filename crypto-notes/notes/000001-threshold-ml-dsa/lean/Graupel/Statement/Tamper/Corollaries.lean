import Graupel.Statement.StrongCorollaries
import Graupel.Statement.Tamper.Release.Costs
/-! # Graupel after a tampered key generation: the bounds with two terms replaced

These are the claims of Corollaries and StandardSolvers for the game with the change, at four counts. The generator's term
stays or gives way to 60 terms on LWE modulo 769, which is no usual instance. Key-only forgery stays, or gives way to MLWE
and SelfTargetMSIS with two calls of the hash, or, for classical adversaries, to EUF-CMA of the stock signer. At the later
counts the factor 2 ^ 1.21 falls on that whole term, so on MLWE too, where Theorem 1 of proofs/graupel.md has it on SelfTargetMSIS
alone. The terms on the PRF, the hash, ring-LWE under the opening key, circular security and the lock's problem stay, with
ε. The game, the premise and the limits are those of Tamper.Claim and Tamper.Release.Claim. The further solvers have the
counts of StandardSolvers, and the uncounted work that StandardSolvers and Corollaries describe. The forger against the
stock signer asks for 2 ^ 38 signatures and solves six systems of 2 ^ 47 linear inequalities in uncounted time. -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-- A message counts as signed at the first online round, at last messages on the same pad inputs, at a true release read
from the ciphertexts, or at a true release read in the clear. -/
inductive Count | opened | answered | released | clear
namespace Count
/-- The chance of a forgery at the count. -/
def chance : Count → ℝ
  | opened => forge F T N C .opened A
  | answered => Release.forge F T N C Release.Answered A
  | released => Release.forge F T N C Release.Opens A
  | clear => Release.forge F T N C Release.Clear A
/-- The term on the evaluator's error. -/
def error (ε : ℝ) : Count → ℝ | clear => 2 * ε | _ => ε
/-- The terms on the PRF and the hash. -/
def outer : Count → ℝ | opened => Tamper.outer F T N C A .opened | _ => Release.outer F T N C A
/-- The terms on the opening key, circular security and the lock. -/
def staying : Count → ℝ
  | opened => advantage openingLwe ((Solver.opening F T N C).run A ()) + advantage circular ((Solver.circular F T N C).run A ()) +
      ∑ m, advantage lockLwe ((Solver.lock F T N C m).run A ())
  | _ => advantage openingLwe ((Release.Solver.opening F T N C).run A ()) +
      advantage circular ((Release.Solver.circular F T N C).run A ()) + ∑ m, advantage lockLwe ((Release.Solver.lock F T N C m).run A ())
/-- The reduction to the generator. -/
def telling : Count → Layer (Given E) (Named (Moves F T N) Change) (Forgery types) Unit (fun _ : Unit => Streams × PlainBlock) Bool
  | opened => Solver.generator F T N C
  | _ => Release.Solver.generator F T N C
/-- The key-only forger. -/
def forging : Count → Layer (Given E) (Named (Moves F T N) Change) (Forgery types) Standard.Instance Standard.Hash (Bytes × Sig)
  | opened => Solver.forger F T N C
  | _ => Release.Solver.forger F T N C
/-- The factor on the term for key-only forgery. -/
def factor : Count → ℝ | opened => 1 | _ => 2 ^ (1.21 : ℝ)
end Count

/-- The classical bound at each count, with x in place of the generator's term and y in place of the forger's chance. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (c : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded F T N A qH M →
  c.chance F T N C A ≤ bound (calls qH M) (c.error ε) (c.outer F T N C A)
    (c.staying F T N C A + x ((c.telling F T N C).run A ())) (c.factor * y ((c.forging F T N C).run A))
/-- The same for the quantum bound. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (c : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumAdversary F T N)
  (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → B.Caps (isOracle F T N) 1 q d h →
  (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  c.chance F T N C A ≤ quantumBound (d * q + calls (q + h) M) (c.error ε) (c.outer F T N C A)
    (c.staying F T N C A + x ((c.telling F T N C).run A ())) (c.factor * y ((c.forging F T N C).run A))
/-- Each choice of the two terms, classical and quantum, and the stock signer for classical adversaries. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
/-- The counts of the further solvers, and the quantum programs that have the chances which the bounds name. -/
def StandardSolvers : Prop := ∀ (c : Count) (E : Evaluator) (F : Primitives E) T N C (M : ℕ), let own := 2 ^ 23 * (M + 2)
  (∀ (A : Adversary F T N) qH, Bounded F T N A qH M → Standard.Few (c.forging F T N C) (c.telling F T N C) A (qH + own)) ∧
  ∀ (B : QuantumAdversary F T N) q d h, B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
    Standard.Solved (c.forging F T N C) (c.telling F T N C) B q d (own + 2 * h)
end Graupel.Tamper
