import Flurry.Proof.OneTarget.Within
import ShortLived.Proof.EnvIdeal
/-! # The bridge from the leak machine to MLWE with a Gaussian secret -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function
open scoped ENNReal
open Common
namespace Flurry.OneTarget
open Common.Gauss Bridged Ladder
variable {M : Machine} {σ1 σ2 : ℝ}

theorem meas_rest : Meas (rest M σ1 σ2) :=
  Meas.comp (κ := gaussAt _ _) (ShortLived.measurable_gaussAt _ _) measurable_fraction.neg
/-- The probability with which the reduction accepts the sample b. -/
def accepts (M : Machine) (σ1 σ2 : ℝ) (D : Hinted Prop) (A : Mat) (b : Vec 6 Fq) : ℝ≥0∞ := ∫⁻ e,
  mean (rest M σ1 σ2 e) fun ν => M.lift D A (fraction e) (b + image A ν) ∂(normal 5 M.a1).prod (normal 6 M.a2)
theorem accepts_le_one (D A b) : accepts M σ1 σ2 D A b ≤ 1 :=
  (lintegral_mono fun _ => mean_le _ fun _ _ => lift_le_one ..).trans_eq (by simp)
theorem measurable_inner (F : M.Fits) (D A b) :
    Measurable fun e : Reals => mean (rest M σ1 σ2 e) fun ν => M.lift D A (fraction e) (b + image A ν) := by
  have m2 : ∀ ν, Measurable fun e : Reals => M.lift D A (fraction e) (b + image A ν) := fun ν =>
    (measurable_lift F D A _).comp measurable_fraction
  exact Measurable.tsum fun ν => (meas_rest ν).mul (m2 ν)
theorem tsum_opened (F : M.Fits) {g : Pair × Pair → Copy → ℝ≥0∞} (hg : ∀ x, Measurable (g x)) :
    ∑' x, ∫⁻ V, g x V ∂opened M σ1 σ2 x = ∫⁻ e, mean (rest M σ1 σ2 e) (fun a => mean (M.wide e) fun c => g (a, c) (M.copy c e))
      ∂(normal 5 M.a1).prod (normal 6 M.a2) := by
  have hs : ∀ i, √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) ≠ 0 := by
    obtain ⟨-, -, -, -, -, w1, w2⟩ := F
    rintro (i | i) <;> exact (Real.sqrt_pos.2 (by simp only [perBlock, Sum.elim_inl, Sum.elim_inr]; linarith)).ne'
  have me : ∀ i, Measurable fun e : Reals => Sum.elim (fracPart e).1 (fracPart e).2 i := by
    rintro (i | i)
    exacts [((measurable_pi_apply i).comp measurable_fst).comp measurable_fraction,
      ((measurable_pi_apply i).comp measurable_snd).comp measurable_fraction]
  have m2 : Meas M.wide := (meas_around hs).comp (u := fun e => WithLp.toLp 2 (Sum.elim (fracPart e).1 (fracPart e).2))
    ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval me))
  exact tsum_two _ meas_rest m2 (fun j => (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => (measurable_const.sub (me i)).div_const _)) hg
theorem hasSum_opened (F : M.Fits) : HasSum (fun x => opened M σ1 σ2 x Set.univ) 1 := by
  have t := tsum_opened (σ1 := σ1) (σ2 := σ2) F (g := fun _ _ => 1) fun _ => measurable_const
  simp only [lintegral_const, one_mul, mean_const] at t
  rw [measure_univ] at t
  exact t ▸ ENNReal.summable.hasSum
/-- The program accepts with the probability accepts. -/
theorem win_toMlwe (F : M.Fits) (D : Hinted Prop) (a : Rho × Mat) (b : Vec 6 Fq) :
    win H (toMlwe M σ1 σ2 D a b) (fun _ => none) = accepts M σ1 σ2 D a.2 b := by
  refine (win_sample_bind H (opening M σ1 σ2) _ _).trans ?_
  have t (x : Pair × Pair) : opening M σ1 σ2 x * win H (beside M.answer (D a.2 (b + image a.2 (x.1 + x.2)))
      (M.first, (opened M σ1 σ2 x Set.univ)⁻¹ • opened M σ1 σ2 x)) (fun _ => none) =
      ∫⁻ V, bridged M (D a.2 (b + image a.2 (x.1 + x.2))) (fun _ => none) M.first V ∂opened M σ1 σ2 x := by
    have e : opening M σ1 σ2 x = opened M σ1 σ2 x Set.univ := by
      unfold opening; rw [dif_pos (hasSum_opened F)]; rfl
    rw [e, beside_eq, win_fst]
    refine term _ _ _ (fun h0 h1 => ?_)
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((hasSum_opened F).tsum_eq ▸ ENNReal.le_tsum (f := fun x => opened M σ1 σ2 x Set.univ) x))
    have := mass_one h0 h1
    exact wins_serve M _ _ _ _
  refine (tsum_congr t).trans ((tsum_opened F fun _ => measurable_bridged M _ _ _).trans ?_)
  refine lintegral_congr fun e => ?_
  simp only [Machine.lift, Machine.wide, Machine.copy, HintMlwe.image_add, add_assoc]
  rfl
theorem pr_toMlwe (F : M.Fits) (D : Hinted Prop) {β : Type} (χ : PMF β) (g : Mat → β → Vec 6 Fq) :
    World.rom.Pr (World.rom.matrix >>= fun a => sample χ >>= fun s => toMlwe M σ1 σ2 D a (g a.2 s)) =
      (mean (unif Mat) fun A => mean χ fun s => accepts M σ1 σ2 D A (g A s)).toReal := by
  rw [World.Pr, pr_eq]
  congr 1
  refine (mean_pure (fun _ => none) fun T =>
    win H (World.rom.matrix >>= fun a => sample χ >>= fun s => toMlwe M σ1 σ2 D a (g a.2 s)) T).trans ?_
  refine (win_sample_bind _ (unif (Rho × Mat)) _ _).trans ?_
  refine (tsum_congr fun a => congrArg _ ((win_sample_bind H χ _ _).trans
    (tsum_congr fun s => congrArg _ (win_toMlwe F D a _)))).trans ?_
  exact (mean_unif_prod fun a : Rho × Mat => mean χ fun s => accepts M σ1 σ2 D a.2 (g a.2 s)).trans
    (mean_const (unif Rho) (mean (unif Mat) fun A => mean χ fun s => accepts M σ1 σ2 D A (g A s)))
theorem mlwe_eq (F : M.Fits) (D : Hinted Prop) : mlweG σ1 σ2 (toMlwe M σ1 σ2 D) =
    (mean (unif Mat) fun A => mean (gauss₂ σ1 σ2) fun s => accepts M σ1 σ2 D A (image A s)).toReal -
      (mean (unif Mat) fun A => mean (unif _) (accepts M σ1 σ2 D A)).toReal := by
  rw [← pr_toMlwe F D (gauss₂ σ1 σ2) image, ← pr_toMlwe F D (unif _) fun _ t => t]
  rfl
/-- A Gaussian of widths a at any centre is a Gaussian of widths σ plus the rest, up to the cost of one rounding. -/
theorem ratio_split (S : Splits M σ1 σ2) (e : Reals) : RatioLe (.ofReal (Real.exp (1 / 2 ^ 100)))
    (gaussAt M.a1 M.a2 (-fraction e)) (conv (gauss₂ σ1 σ2) (rest M σ1 σ2 e)) := by
  obtain ⟨p1, p2, l1, l2, w1, w2⟩ := S
  have d1 : 0 < M.a1 ^ 2 - σ1 ^ 2 := by nlinarith
  have d2 : 0 < M.a2 ^ 2 - σ2 ^ 2 := by nlinarith
  refine (ShortLived.Env.Plan.ratioLe_split (σ0 := (σ1, σ2)) (σ' := (√(M.a1 ^ 2 - σ1 ^ 2), √(M.a2 ^ 2 - σ2 ^ 2))) p1 p2
    (Real.sqrt_pos.2 d1) (Real.sqrt_pos.2 d2) (p1.trans l1) (p2.trans l2) (by rw [Real.sq_sqrt d1.le]; ring)
    (by rw [Real.sq_sqrt d2.le]; ring) w1 w2 (-fraction e)).mono (ENNReal.ofReal_le_ofReal ?_)
  rw [div_pow, ← exp_logBand (by norm_num)]
  exact Real.exp_le_exp.2 r0_small
theorem run_true (F : M.Fits) (S : Splits M σ1 σ2) (D : Hinted Prop) : run M D True ≤ .ofReal (Real.exp (1 / 2 ^ 100)) *
    mean (unif Mat) fun A => mean (gauss₂ σ1 σ2) fun s => accepts M σ1 σ2 D A (image A s) := by
  have := normal_fraction₂ (a1 := M.a1) (a2 := M.a2) (by linarith [F.2.1]) (by linarith [F.2.2.1])
    (fun f s => mean (unif Mat) fun A => M.lift D A f (image A s)) fun s =>
      Bridged.measurable_mean _ fun A => measurable_lift F D A _
  simp only [Bridged.run, Bridged.shown, if_true, mean_pure']
  refine this.trans_le ?_
  simp only [accepts]
  rw [mean_congr _ fun A _ => (lintegral_mean _ _ fun s => measurable_inner F D A (image A s)).symm,
    ← lintegral_mean _ _ fun A => Bridged.measurable_mean _ fun s => measurable_inner F D A (image A s),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  refine ((ratio_split S e).mean_le _).trans (mul_le_mul_right (le_of_eq ?_) _)
  simp only [conv, mean_bind', mean_pure', HintMlwe.image_add]
  exact (mean_congr _ fun s _ => mean_comm ..).trans (mean_comm ..)
theorem run_false (F : M.Fits) (D : Hinted Prop) :
    (mean (unif Mat) fun A => mean (unif _) (accepts M σ1 σ2 D A)) = run M D False := by
  simp only [Bridged.run, Bridged.shown, if_false]
  unfold accepts
  rw [mean_congr _ fun A _ => (lintegral_mean _ _ fun b => measurable_inner F D A b).symm,
    ← lintegral_mean _ _ fun A => Bridged.measurable_mean _ fun b => measurable_inner F D A b]
  refine lintegral_congr fun e => mean_congr _ fun A _ => ?_
  rw [mean_comm]
  exact (mean_congr _ fun ν _ => (mean_unif_equiv (Equiv.addRight (image A ν)) _)).trans (mean_const _ _)

theorem bridge : Bridge := by
  intro M F σ1 σ2 S n cap hC D hv
  have top : ∀ real, whole M D real ≠ ⊤ := fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (whole_le_one ..)
  have hc : 0 ≤ rounding cap := (Real.exp_pos _).le
  have hk : 0 ≤ Real.exp (1 / 2 ^ 100) := (Real.exp_pos _).le
  have hS : (mean (unif Mat) fun A => mean (gauss₂ σ1 σ2) fun s => accepts M σ1 σ2 D A (image A s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => accepts_le_one ..)
  have c1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS))
    ((sides F hC D hv True).1.trans (mul_le_mul_right (run_true F S D) _))
  have c2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (top _)) (sides F hC D hv False).2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hk] at c1 c2
  have e : rounding (cap + 1) = rounding cap * Real.exp (1 / 2 ^ 100) := by
    rw [rounding, rounding, ← Real.exp_add]; push_cast; ring_nf
  rw [chance_eq M F.1, chance_eq M F.1, mlwe_eq F, run_false F, e]
  refine c1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hk) hc
end Flurry.OneTarget
