import Graupel.Proof.StrongCorollaries
import Graupel.Turns.Whole.Statement.Corollaries
/-! # Graupel with tokens: the bounds rise with each term, so upper bounds on the terms may be put in -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}

theorem rises {n ε o b b' c c' : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (lb : b ≤ b') (lc : c ≤ c') :
    tokensBound n ε o b c ≤ tokensBound n ε o b' c' ∧ quantumTokensBound n ε o b c ≤ quantumTokensBound n ε o b' c' := by
  obtain ⟨r0, r⟩ := Sizes.rejection_mono c0 lc
  simp only [tokensBound, quantumTokensBound]
  constructor <;> gcongr
theorem calls_pos (qH M : ℕ) : 0 ≤ calls qH M := by unfold calls; positivity
/-- What the claims use of the reductions. -/
structure Ready : Prop where
  (named : Solver.Named) (named' : Opening.Solver.Named)
  (blocks : ∀ (E : Evaluator) (F : Primitives E) Z C A, Asks ((Solver.generator F Z C).run A ()) (2 ^ 64))
  (blocks' : ∀ (E : Evaluator) (F : Primitives E) Z C A, Asks ((Opening.Solver.generator F Z C).run A ()) (2 ^ 64))
variable (h : Ready) (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B)
include h u f
set_option exponentiation.threshold 600 in
theorem late {n ε o : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let c := 2 ^ (1.21 : ℝ) * advForgery F Z C A; let c' := 2 ^ (1.21 : ℝ) * y ((Solver.forger F Z C).run A)
    tokensBound n ε o (machinery F Z C A) c ≤ tokensBound n ε o (machineryWith F Z C x A) c' ∧
      quantumTokensBound n ε o (machinery F Z C A) c ≤ quantumTokensBound n ε o (machineryWith F Z C x A) c' := by
  obtain ⟨-, -, g, -, k⟩ := h.named E F Z C A
  have := g.trans_le (Top.generator_term u _ (h.blocks E F Z C A))
  exact rises n0 e (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)) (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (by unfold machineryWith; linarith) (mul_le_mul_of_nonneg_left (k.trans_le (f _)) (by positivity))
theorem early {n ε o : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let c := Opening.advForgery F Z C A; let c' := y ((Opening.Solver.forger F Z C).run A)
    tokensBound n ε o (Opening.machinery F Z C A) c ≤ tokensBound n ε o (Opening.machineryWith F Z C x A) c' ∧
      quantumTokensBound n ε o (Opening.machinery F Z C A) c ≤ quantumTokensBound n ε o (Opening.machineryWith F Z C x A) c' := by
  have := Top.generator_term u _ (h.blocks' E F Z C A)
  exact rises n0 e (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)) ENNReal.toReal_nonneg
    (by unfold Opening.machineryWith; linarith) ((h.named' E F Z C A).2.trans_le (f _))
theorem unforgeableWith (a : Unforgeable) (b : MembersAlone) (c : Opening.Unforgeable) : UnforgeableWith x y :=
  fun E F Z C ε A qH M fit few e ok bd =>
  have l o := (late F Z C A h u f (o := o) (calls_pos qH M) e).1
  ⟨fun m => (a E F Z C m ε A qH M fit few e ok bd).trans (l _), fun no =>
    ⟨fun m => ((b E F Z C m ε fit few e ok no).1 A qH M bd).trans (l _),
      ((c E F Z C ε fit few e ok no).1 A qH M bd).trans (early F Z C A h u f (calls_pos qH M) e).1⟩⟩
omit u f
theorem fromStandard_of (a : Unforgeable) (b : MembersAlone) (c : Opening.Unforgeable) : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith h u (Top.key_term v) a b c, fun E F Z C ε B q d k M fit few e ok no caps sends =>
    have n0 : 0 ≤ (d * q : ℝ) + calls (q + k) M := add_nonneg (by positivity) (calls_pos ..)
    ⟨fun m => ((b E F Z C m ε fit few e ok no).2 B q d k M caps sends).trans
        (late F Z C B.shadow h u (Top.key_term v) n0 e).2,
      ((c E F Z C ε fit few e ok no).2 B q d k M caps sends).trans (early F Z C B.shadow h u (Top.key_term v) n0 e).2⟩⟩,
    fun L pre S low high => unforgeableWith h u (fun B => Ending.toStock B L pre S low high) a b c⟩
end Graupel.Turns.Whole
