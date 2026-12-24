import Ml87.Glaze.Game.Proof.ContinuousBlock
import Ml87.Glaze.Game.Proof.ContinuousRound
import Ml87.Glaze.Game.Proof.Grid
-- A copy of `Glaze.Game.Proof.Continuous` at the constants of ML-DSA-87.
/-! # From the grid to continuous errors -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly JointTest Classical Function NormalForm
open scoped ENNReal

namespace NormalForm
/-- The chance that a program accepts. -/
def passes (p : P Prop) : ℝ≥0∞ := law p (fun _ => none) True
theorem pr_eq (p : P Prop) : Pr p = (passes p).toReal := (rfl)
theorem passes_sample {α : Type} (p : PMF α) (k : α → P Prop) : passes (sample p >>= k) = mean p fun a => passes (k a) := (rfl)
theorem passes_le (p : P Prop) : passes p ≤ 1 := PMF.coe_le_one ..

variable (D : Pair → Rho × Mat → Common.Vec 8 Fq → P Prop)
/-- The chance of `D` on the fraction of `x` and the image of its integer part, for `x` drawn from `p`. -/
def onReal (p : PMF Pair) : ℝ≥0∞ := mean (Common.unif Mat) fun A => mean p fun x => mean (Common.unif Rho) fun ρ =>
  passes (D (view x).1 (ρ, A) (A.app (view x).2.1 + (view x).2.2))
/-- The chance of `D` on the fraction of `x` and a uniform vector. -/
def onIdeal (p : PMF Pair) : ℝ≥0∞ := mean (Common.unif Mat) fun A => mean p fun x => mean (Common.unif Rho) fun ρ =>
  mean (Common.unif _) fun t => passes (D (view x).1 (ρ, A) t)
theorem passes_normalForm (a : Square × Mat) (b : Pair) : passes (normalForm D a b) = ind (Injective a.1.app) *
    mean (Common.unif Rho) fun ρ => passes (D (view b).1 (ρ, cancelling a) ((cancelling a).app (view b).2.1 + (view b).2.2)) := by
  by_cases h : Injective a.1.app
  · rw [ind_pos h, one_mul]; exact (congrArg passes (if_pos h)).trans (passes_sample _ _)
  · rw [ind_neg h, zero_mul]; exact (congrArg passes (if_neg h)).trans (PMF.pure_apply_of_ne _ _ (by simp))
theorem continuous_eq (σ : ℝ × ℝ) : continuousMlwe (narrower σ) rounding (normalForm D) =
    regular.toReal * ((onReal D (errors σ)).toReal - (onIdeal D (errors σ)).toReal) := by
  rw [mul_sub, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, onReal, onIdeal, ← mean_cancelling, ← mean_cancelling, continuousMlwe]
  simp only [pr_eq, passes_sample, passes_normalForm, mean_mul]
  refine congrArg₂ (·.toReal - ·.toReal) (mean_congr _ fun a _ => ?_) (mean_congr _ fun a _ => congrArg _ ?_)
  · by_cases h : Injective a.1.app
    · refine congrArg _ ((mean_congr _ fun x _ => ?_).trans (mean_const ..))
      rw [mean_blurred σ (a.1.app x, a.2.app x) fun v => mean (Common.unif Rho) fun ρ =>
        passes (D v.1 (ρ, cancelling a) ((cancelling a).app v.2.1 + v.2.2))]
      simp only [app_add, cancels a h, add_add_add_comm _ (-a.2.app x), neg_add_cancel, add_zero]
    · simp only [ind_neg h, zero_mul]
  · refine .trans (mean_congr _ fun u _ => mean_blurred σ u fun v => mean (Common.unif Rho) fun ρ =>
      passes (D v.1 (ρ, cancelling a) ((cancelling a).app v.2.1 + v.2.2))) ((mean_comm ..).trans (mean_congr _ fun b _ => ?_))
    rw [mean_unif_prod]
    refine .trans (mean_congr _ fun u _ => ?_) (mean_const (Common.unif (Common.Vec 7 Fq)) _)
    refine (mean_comm ..).trans (mean_congr _ fun ρ _ => ?_)
    simp only [← add_assoc]
    exact mean_unif_equiv (.addLeft ((cancelling a).app ((view b).2.1 + u) + (view b).2.2)) fun t => passes (D (view b).1 (ρ, cancelling a) t)
theorem real_eq (σ : ℝ × ℝ) : Pr (do
    let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid σ); D x.1 a (image a.2 x.2)) =
      (onReal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := by
  rw [pr_eq, passes_sample, onReal, mean_unif_prod, mean_comm]
  refine congrArg _ (mean_congr _ fun A _ => ?_)
  simp only [passes_sample, onGrid, mean_map]
  exact mean_comm ..
theorem ideal_eq (σ : ℝ × ℝ) : Pr (do
    let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid σ); D x.1 a (← sample (Common.unif _))) =
      (onIdeal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := by
  rw [pr_eq, passes_sample, onIdeal, mean_unif_prod, mean_comm]
  refine congrArg _ (mean_congr _ fun A _ => ?_)
  simp only [passes_sample, onGrid, mean_map]
  exact mean_comm ..
theorem carried {p p' : PMF Pair} {k : ℝ} (hk : 0 ≤ k) (h : RatioLe (.ofReal k) p p') {φ : Mat → Pair → ℝ≥0∞} (one : ∀ A x, φ A x ≤ 1) :
    (mean (Common.unif Mat) fun A => mean p (φ A)).toReal ≤ k * (mean (Common.unif Mat) fun A => mean p' (φ A)).toReal := by
  have le : (mean (Common.unif Mat) fun A => mean p' (φ A)) ≤ 1 := mean_le_one _ fun _ => mean_le_one _ (one _)
  rw [← ENNReal.toReal_ofReal hk, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top le)) ?_
  rw [← mean_mul]; exact mean_mono _ fun A _ => h.mean_le _
end NormalForm

theorem grid_link : GridLink := by
  intro σ D y h₁ h₂ hy
  have real : (onReal D _).toReal ≤ _ * (onReal D _).toReal :=
    carried (by positivity) (covers_errors h₁ h₂).1 fun _ _ => mean_le_one _ fun _ => passes_le _
  have ideal : (onIdeal D _).toReal ≤ _ * (onIdeal D _).toReal :=
    carried (by positivity) (covers_errors h₁ h₂).2 fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
  have grid : gridMlwe σ D = _ := congrArg₂ (· - ·) (real_eq D σ) (ideal_eq D σ)
  replace hy := (ideal_eq D σ).ge.trans hy
  rw [grid, continuous_eq D, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have i0 : 0 ≤ (onIdeal D (gauss₂ (64 * σ.1) (64 * σ.2))).toReal := ENNReal.toReal_nonneg
  have gap := le_abs_self ((onReal D (errors σ)).toReal - (onIdeal D (errors σ)).toReal)
  have block := mul_le_mul_of_nonneg_right regular_ge (abs_nonneg ((onReal D (errors σ)).toReal - (onIdeal D (errors σ)).toReal))
  linarith

/-- The deviations on the grid are wide enough. -/
theorem grid_wide (ρ : Row) : (2⁻¹ : ℝ) ≤ ρ.grid.1 ∧ (2⁻¹ : ℝ) ≤ ρ.grid.2 := by
  have : (2⁻¹ : ℚ) ≤ ρ.grid.1 ∧ (2⁻¹ : ℚ) ≤ ρ.grid.2 := by unfold Row.grid; split_ifs <;> norm_num
  exact ⟨le_of_eq_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 this.1), le_of_eq_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 this.2)⟩
/-- The link under the price of the step to the grid. -/
theorem step_link (ρ : Row) {D : Pair → World.rom.Distinguisher (Common.Vec 8 Fq)} {y : ℝ} (hy : Pr (do
      let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid (ρ.grid.1, ρ.grid.2)); D x.1 a (← sample (Common.unif _))) ≤ y) :
    gridStep ρ (gridMlwe (ρ.grid.1, ρ.grid.2) D + y) ≤
      gridStep ρ ((1 + 2⁻¹ ^ 14) * (|continuousMlwe (narrower (ρ.grid.1, ρ.grid.2)) rounding (normalForm D)| + y)) := by
  refine gridStep_mono _ ?_ (grid_link _ D y (grid_wide ρ).1 (grid_wide ρ).2 hy)
  have grid : gridMlwe (ρ.grid.1, ρ.grid.2) D = _ := congrArg₂ (· - ·) (real_eq D _) (ideal_eq D _)
  have := (ideal_eq D _).ge.trans hy
  rw [grid, sub_add]
  exact sub_nonneg.2 ((sub_nonpos.2 this).trans ENNReal.toReal_nonneg)
open Real in
theorem link_cost : LinkCost := fun ρ x hx => by
  refine (gridStep_mono ρ (by positivity) (mul_le_mul ((add_comm ..).trans_le (add_one_le_exp (2⁻¹ ^ 14))) (le_max_right (2⁻¹ ^ 192) x) hx
    (exp_pos _).le)).trans ?_
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) x
  generalize max (2⁻¹ ^ 192 : ℝ) x = m at lo
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) lo
  have l := log_le_log (by positivity) lo
  have d : (2 : ℝ) ^ (if ρ.T = 5 then -6.1 else -7.5 : ℝ) ≤ 2 ^ (-6 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by split <;> norm_num)
  rw [rpow_neg zero_le_two, show (6 : ℝ) = (6 : ℕ) by norm_num, rpow_natCast] at d
  rw [log_pow, log_inv] at l
  rw [gridStep, ← mul_assoc, ← exp_add, rpow_def_of_pos (by positivity), rpow_def_of_pos two_pos 0.04, log_mul (exp_pos _).ne' m0.ne', log_exp,
    ← exp_log m0, ← exp_add, log_exp]
  refine exp_le_exp.2 ?_
  push_cast at l
  nlinarith [log_two_gt_d9]
/-- On a uniform vector, a forgery solves SelfTargetMSIS. -/
theorem uniform_le (ends : Ends) {ρ : Row} (U : PieceSet ρ) (B : Deal ρ → Public → P (Bytes × Sig)) : Pr (do
      let a ← sample (Common.unif (Rho × Mat)); let x ← sample (onGrid (ρ.grid.1, ρ.grid.2)); let b ← sample (Common.unif _)
      let o ← sample (toOpen U x.1); accepting B o.1 a (b + image a.2 o.2)) ≤
    World.rom.stmsis87 (solving (do let x ← onGrid (ρ.grid.1, ρ.grid.2); (·.1) <$> toOpen U x.1) B) := by
  have h := (ends _ B).1 (mappedDeal U)
  have e : World.rom.stmsis87 (solving ((mappedDeal U).map (·.1)) B) =
      World.rom.stmsis87 (solving (do let x ← onGrid (ρ.grid.1, ρ.grid.2); (·.1) <$> toOpen U x.1) B) := by
    refine congrArg (fun known => World.rom.stmsis87 (solving known B)) ?_
    rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl
  let D : Pair → Rho × Mat → Common.Vec 8 Fq → P Prop := fun r a b => do
    let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)
  have real : keyOnly (mappedDeal U) B = (onReal D (gauss₂ (64 * ρ.grid.1) (64 * ρ.grid.2))).toReal := by
    have key : keyOnly (mappedDeal U) B = (mean (Common.unif (Rho × Mat)) fun a =>
      mean (mappedDeal U) fun d => passes (accepting B d.1 a (image a.2 d.2))).toReal := rfl
    rw [key, onReal, mean_unif_prod, mean_comm]
    refine congrArg _ (mean_congr _ fun A _ => ?_)
    simp only [mappedDeal, onGrid, mean_bind, mean_map, image_add]
    refine (mean_comm ..).trans (mean_congr _ fun x _ => mean_congr _ fun ρ _ => .symm ?_)
    exact passes_sample (toOpen U (view x).1) fun o => accepting B o.1 (ρ, A) (A.app (view x).2.1 + (view x).2.2 + image A o.2)
  have gap : decides (mappedDeal U) (accepting B) = _ := (decides_shift ..).trans
    (congrArg₂ (· - ·) (real_eq D (ρ.grid.1, ρ.grid.2)) (ideal_eq D (ρ.grid.1, ρ.grid.2)))
  rw [e, real, gap] at h
  exact (ideal_eq D _).trans_le (by linarith)
/-- The end on the grid is at most the end at continuous errors. -/
theorem grid_le (ends : Ends) {ρ : Row} (U : PieceSet ρ) (B : Deal ρ → Public → P (Bytes × Sig)) :
    gridStep ρ (gridMlwe (ρ.grid.1, ρ.grid.2) (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      World.rom.stmsis87 (solving (do let x ← onGrid (ρ.grid.1, ρ.grid.2); (·.1) <$> toOpen U x.1) B)) ≤ hardnessContinuous U B :=
  step_link ρ (uniform_le ends U B)

theorem toContinuous_of (top : ToKeyOnly) (ends : Ends) : ToContinuous := by
  intro Γ n C U j A fit sub cnt lt
  refine (top Γ n C U j A fit sub cnt).trans (Numbers.bound_mono fit _ (keyOnly_nonneg _ _) (le_trans ?_ (grid_le ends U _)))
  refine (keyOnly_step U fit.row lt _).trans (gridStep_mono _ (keyOnly_nonneg ..) (((ends _ _).1 _).trans_eq ?_))
  refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis87 (solving known _)) ?_)
  rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl

theorem fractions_blind : FractionsBlind := by
  intro V _ s read D
  have f {n : ℕ} (b : Common.Vec n Fq) (e : Common.Vec n ℝ) (i) : Int.fract (noisy b e i) = Int.fract (e i) := by
    refine Int.fract_eq_fract.2 ⟨(b i).val - q * ⌊((b i).val + e i) / q⌋, ?_⟩
    rw [noisy, Int.fract, mul_sub (q : ℝ), mul_div_cancel₀ _ (by norm_num [q])]
    push_cast; ring
  simp only [continuousMlwe, blurred, f, pr_eq, passes_sample, mean_const, sub_self]

theorem defined : Defined := ⟨measurable_rounding, fun _ => measurable_noisy,
  fun a h => existsUnique_of_exists_of_unique (cancel_exists a h) fun _ _ e e' => cancel_unique h fun v => (e v).trans (e' v).symm⟩

end Glaze.Game
