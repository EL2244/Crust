import Graupel.Statement.StrongCorollaries
import Graupel.Turns.Whole.Statement.Opening.Costs
/-! # Graupel with tokens and by turns: the bounds with other problems put in

The bounds on forgery have a term on key-only forgery of ML-DSA-65 and a term on the generator. The claims here put other
problems in their place, as Graupel/Statement/Corollaries does for Graupel, which says what these steps assume and cost.
The generator gives way to 60 terms of LWE modulo 769 in dimension 767, with noise from a ramp on 16 values. Key-only
forgery gives way to ML-DSA-65's MLWE and SelfTargetMSIS, or to EUF-CMA of the stock signer.

At approval and at the locks the factor 2 ^ 1.21 falls on the whole term for the key, so on MLWE too. With each advantage
at 2 ^ (-128), 2 ^ 84 calls and 2 ^ 64 messages the bound is near 2 ^ (-121.6) (computed), and MLWE loses 2.1 bits at the proved
rate 3 / 4 of the key test, where the bound of proofs/graupel.md loses 0.48. The estimates for lattice attacks on the key lie above 2 ^ (-128) at these calls (Searched in Graupel/Witness/LossSpec). This LWE is no usual instance, and its count of 2 ^ 75 samples is
part of the assumption. The solvers' work is not counted (see Costs and Graupel/Statement/StandardSolvers). The quantum
claims are read at the classical shadow, and StandardSolvers names the programs that have these advantages.

SelfTargetMSIS is the form with two calls of the hash. For classical adversaries the step to the published form adds
about n ^ 2 / 2 ^ 384 to the term for the key, under the factor, at n = qH + 2 ^ 24 (M + 2), which is a loose count. With
2 ^ 100 messages and all advantages at zero it moves the bound from 2 ^ (-130.27) to 2 ^ (-125.6) at 2 ^ 128 calls and to
2 ^ (-62) at 2 ^ 160 (computed at the proved rate 3 / 4 of the key test), and it voids the bound at 2 ^ 192. No claim takes this step for quantum adversaries. The
stock signer draws from ideal distributions, and the step to the derived draws of FIPS 204 is not taken here. The terms on
the PRFs, the hash, searches, tokens, ring-LWE under the opening key, circular security and the lock stay, with all
premises and limits of Claim and Opening/Claim. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
  (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Adversary F Z (Forgery types))

/-- The term machinery, with x in place of the generator's term, for the counts at approval and at the locks. -/
def machineryWith : ℝ :=
  machinery F Z C A - advGenerator F Z C A + x ((Solver.generator F Z C).run A ())
/-- The same for the count at the opening. -/
def Opening.machineryWith : ℝ := Opening.machinery F Z C A - advantage generator ((Opening.Solver.generator F Z C).run A ()) +
  x ((Opening.Solver.generator F Z C).run A ())
/-- The classical bounds, with x in place of the generator's term and y in place of the forger's chance: Unforgeable at
both counts, and for keys with no approvers MembersAlone and the bound at the opening. -/
def UnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z A qH M →
  let late (outer : ℝ) := tokensBound (calls qH M) ε outer (machineryWith F Z C x A) (2 ^ (1.21 : ℝ) * y ((Solver.forger F Z C).run A))
  (∀ moment, chance F Z (goal F Z moment) C A ≤
    late (outer F Z C A + advPairPrf F Z C (barred F Z) A + advApprovalPrf F Z C (barred F Z) A + search qH M)) ∧
  (Z.approvers = false → (∀ moment, chance F Z (goal F Z moment) C A ≤ late (outer F Z C A)) ∧
    chance F Z (Opening.goal F Z) C A ≤ tokensBound (calls qH M) ε (Opening.outer F Z C A) (Opening.machineryWith F Z C x A)
      (y ((Opening.Solver.forger F Z C).run A)))
/-- The quantum bounds, which are for keys with no approvers. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableWith : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε →
  E.Correct ε → Z.approvers = false → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F Z (Forgery types) := B.shadow; let D := d * q + calls (q + h) M
  (∀ moment, chance F Z (goal F Z moment) C A ≤ quantumTokensBound D ε (outer F Z C A) (machineryWith F Z C x A)
    (2 ^ (1.21 : ℝ) * y ((Solver.forger F Z C).run A))) ∧
  chance F Z (Opening.goal F Z) C A ≤ quantumTokensBound D ε (Opening.outer F Z C A) (Opening.machineryWith F Z C x A)
    (y ((Opening.Solver.forger F Z C).run A))
/-- Each choice of the two terms gives a bound. With EUF-CMA of the stock signer the bound is classical, and L, pre and S
are those of Graupel.FromStock. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y ∧ QuantumUnforgeableWith x y) ∧
  ∀ (L : ℕ) (pre : Bytes) (S : LowBits.Solver), 814 ≤ L → L ≤ 2 ^ 64 → UnforgeableWith x fun B =>
    World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)) + 1 / 2 ^ 199
/-- The calls of the new solvers around a classical adversary, and their quantum programs. -/
def StandardSolvers : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (M : ℕ),
  let n := 2 ^ 24 * (M + 2)
  (∀ (A : Adversary F Z (Forgery types)) qH, Bounded F Z A qH M →
    Standard.Few (Solver.forger F Z C) (Solver.generator F Z C) A (qH + n) ∧
    Standard.Few (Opening.Solver.forger F Z C) (Opening.Solver.generator F Z C) A (qH + n)) ∧
  ∀ (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) q d h,
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    Standard.Solved (Solver.forger F Z C) (Solver.generator F Z C) B q d (n + 2 * h) ∧
    Standard.Solved (Opening.Solver.forger F Z C) (Opening.Solver.generator F Z C) B q d (n + 2 * h)
end Graupel.Turns.Whole
