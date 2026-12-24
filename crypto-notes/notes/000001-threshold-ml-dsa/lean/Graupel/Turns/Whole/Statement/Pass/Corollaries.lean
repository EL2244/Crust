import Graupel.Statement.StrongCorollaries
import Graupel.Turns.Whole.Statement.Pass.Costs
/-! # Graupel with tokens: the bounds at a pass with other problems put in

These are the claims of Graupel/Turns/Whole/Statement/Corollaries for the count at a pass, with the same steps, costs and
limits. The generator gives way to 60 terms of LWE modulo 769, which is no usual instance. Key-only forgery gives way to
MLWE and SelfTargetMSIS with two calls of the hash, or, for classical adversaries, to EUF-CMA of the stock signer on ideal
draws. The factor 2 ^ 1.21 falls on the whole term for the key, so on MLWE too, where the bound of proofs/graupel.md has it on
SelfTargetMSIS alone. The other terms stay, and the solvers' work is not counted. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
  (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Adversary F Z (Forgery types))

/-- The term machinery, with x in place of the generator's term. -/
def machineryWith : ℝ := machinery F Z C A - advGenerator F Z C A + x ((Solver.generator F Z C).run A ())
/-- The classical bounds, with x in place of the generator's term and y in place of the forger's chance: Unforgeable, and
for keys with no approvers MembersAlone. -/
def UnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z A qH M →
  let bound (outer : ℝ) := tokensBound (calls qH M) ε outer (machineryWith F Z C x A)
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F Z C).run A))
  chance F Z (goal F Z) C A ≤
    bound (outer F Z C A + advPairPrf F Z C (barred F Z) A + advApprovalPrf F Z C (barred F Z) A + search qH M) ∧
  (Z.approvers = false → chance F Z (goal F Z) C A ≤ bound (outer F Z C A))
/-- The quantum bound, which is for keys with no approvers. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε →
  E.Correct ε → Z.approvers = false → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F Z (Forgery types) := B.shadow
  chance F Z (goal F Z) C A ≤ quantumTokensBound (d * q + calls (q + h) M) ε (outer F Z C A) (machineryWith F Z C x A)
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F Z C).run A))
/-- Each choice of the two terms gives a bound. With EUF-CMA of the stock signer the bound is classical, and L, pre and S
are those of Graupel.FromStock. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ (L : ℕ) (pre : Bytes) (S : LowBits.Solver), 814 ≤ L → L ≤ 2 ^ 64 → UnforgeableWith x fun B =>
    World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)) + 1 / 2 ^ 199
/-- The calls of the new solvers around a classical adversary, and their quantum programs. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (M : ℕ),
  let n := 2 ^ 24 * (M + 2)
  (∀ (A : Adversary F Z (Forgery types)) qH, Bounded F Z A qH M →
    Standard.Few (Solver.forger F Z C) (Solver.generator F Z C) A (qH + n)) ∧
  ∀ (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) q d h,
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Standard.Solved (Solver.forger F Z C) (Solver.generator F Z C) B q d (n + 2 * h)
end Graupel.Turns.Whole.Pass
