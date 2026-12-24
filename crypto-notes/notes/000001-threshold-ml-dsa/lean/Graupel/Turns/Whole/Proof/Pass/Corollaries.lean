import Graupel.Turns.Whole.Proof.Corollaries
import Graupel.Turns.Whole.Proof.Pass.Costs
import Graupel.Turns.Whole.Statement.Pass.Corollaries
/-! # Graupel with tokens, the count at a pass: the bounds with other problems put in -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
attribute [local irreducible] Law.Calls in
theorem generator_asks : Asks ((Solver.generator F Z C).run A ()) (2 ^ 64) := by
  rw [Solver.run_generator F Z C A]; exact asks_blocks F Z C A
variable (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B)
include u f
set_option exponentiation.threshold 600 in
theorem raised {n ε o : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let c := 2 ^ (1.21 : ℝ) * advForgery F Z C A; let c' := 2 ^ (1.21 : ℝ) * y ((Solver.forger F Z C).run A)
    tokensBound n ε o (machinery F Z C A) c ≤ tokensBound n ε o (machineryWith F Z C x A) c' ∧
      quantumTokensBound n ε o (machinery F Z C A) c ≤ quantumTokensBound n ε o (machineryWith F Z C x A) c' := by
  obtain ⟨-, -, g, -, k⟩ := Solver.named E F Z C A
  have := g.trans_le (Top.generator_term u _ (generator_asks F Z C A))
  exact rises n0 e (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (by unfold machineryWith; linarith) (mul_le_mul_of_nonneg_left (k.trans_le (f _)) (by positivity))
theorem unforgeableWith (a : Unforgeable) (b : MembersAlone) : UnforgeableWith x y := fun E F Z C ε A qH M fit few e ok bd =>
  have l o := (raised F Z C A u f (o := o) (calls_pos qH M) e).1
  ⟨(a E F Z C ε A qH M fit few e ok bd).trans (l _), fun no => ((b E F Z C ε fit few e ok no).1 A qH M bd).trans (l _)⟩
omit u f
theorem fromStandard_of (a : Unforgeable) (b : MembersAlone) : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v) a b, fun E F Z C ε B q d k M fit few e ok no caps sends =>
    ((b E F Z C ε fit few e ok no).2 B q d k M caps sends).trans (raised F Z C B.shadow u (Top.key_term v)
      (add_nonneg (by positivity) (calls_pos ..)) e).2⟩,
    fun L pre S low high => unforgeableWith u (fun B => Graupel.Ending.toStock B L pre S low high) a b⟩
attribute [local irreducible] Law.Calls in
theorem standardSolvers : StandardSolvers := fun _ F Z C _ =>
  ⟨fun A _ b => Standard.few (Solver.counted_forger F Z C fun x => (b x).2) (Solver.profile_forger F Z C) (fun x => (b x).1)
    (generator_asks F Z C A), fun B _ _ _ caps' s => Standard.solved caps' (Solver.counted_forger F Z C s)
      (Solver.profile_forger F Z C) (Solver.counted_generator F Z C s) (generator_asks F Z C B.shadow)⟩
end Graupel.Turns.Whole.Pass
