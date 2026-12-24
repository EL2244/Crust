import Flurry.Proof.HintStart
import Flurry.Proof.HintProgram
import Common.Ladder.Proof.Rounded
import Common.Ladder.Proof.Wide
import Common.Tools.GaussFraction
import Common.Tools.Ratio
import ShortLived.Proof.Copied
import Common.Dist
import Common.Prog
import Common.MLDSA
import Common.Tools.Mean
import Common.Oracle
import Common.HintMlwe.Proof.Sample
import Common.Tools.GaussBand
import Common.Tools.GaussHintOne
import Common.Tools.GaussHintLaw
import Common.Basic
import Common.Hardness
import Common.Tools.GaussMeasure

/-! # The bridge from the leak machine to ML-DSA-65's MLWE -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function
open scoped ENNReal

open Common
namespace Flurry.Bridged
open Common.Gauss

/-- The mean of the machine's value over A, the secret and the vector shown. -/
def whole (M : Machine) (D : Hinted Prop) (real : Prop) : ℝ≥0∞ :=
  mean (gauss₂ M.π1 M.π2) fun s => mean (unif Mat) fun A => mean (shown real A s) fun t =>
    value M s (D A t) (fun _ => none) M.first

theorem whole_le_one (M D real) : whole M D real ≤ 1 :=
  mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => value_le_one ..

theorem chance_eq (M : Machine) (h : ∀ T, 2 < (M.row T).σ1 ∧ 2 < (M.row T).σ2) (D : Hinted Prop) (real : Prop) :
    M.chance real D = (whole M D real).toReal := by
  rw [Machine.chance, Pr, HintMlwe.law_draws (M.draw real) fun A x => beside (M.hint x.1) (D A x.2) M.first, whole,
    mean_comm (gauss₂ _ _)]
  simp only [Machine.draw, mean_bind', mean_pure', law_beside M h]
  rfl

theorem r0_small : logBand 2 2816 ≤ 1 / 2 ^ 100 := by
  refine logBand_two_le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(100.4 : ℝ) ≤ -100)).trans ?_)
  rw [Real.rpow_neg (by norm_num), one_div]
  norm_cast

/-- Both cases of the reduction lie within the cost of rounding of the machine. -/
theorem sides {M : Machine} (F : M.Fits) (D : Hinted Prop) {v : ℕ} (hv : ∀ A t, Law.Calls Sum.isRight (D A t) v) (real : Prop) :
    whole M D real ≤ .ofReal (rounding v) * run M D real ∧ run M D real ≤ .ofReal (rounding v) * whole M D real := by
  obtain ⟨hσ, ha1, ha2, hp1, hp2, w1, w2⟩ := F
  have ha : ∀ i, 0 < perBlock M.a1 M.a2 i := by rintro (i | i) <;> simp only [perBlock, Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hp : ∀ i, 0 < perBlock M.π1 M.π2 i := by rintro (i | i); exacts [hp1, hp2]
  have hw : ∀ i, 4 ≤ perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2 := by rintro (i | i); exacts [w1, w2]
  have hP : ∀ i, 0 < first M i := fun i =>
    sub_pos.2 (one_div_lt_one_div_of_lt (pow_pos (ha i) 2) (by linarith [hw i]))
  let sg : Place → ℝ := fun i => (√(first M i))⁻¹
  have hsg : ∀ i, first M i * sg i ^ 2 = 1 := fun i => by
    simp only [sg]; rw [inv_pow, Real.sq_sqrt (hP i).le, mul_inv_cancel₀ (hP i).ne']
  have hsm : ∀ i, (2 : ℝ) ≤ √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) :=
    fun i => Real.le_sqrt_of_sq_le (by linarith [hw i])
  have W : ∀ i, OneHint.Widths (perBlock M.π1 M.π2 i) (sg i) (perBlock M.a1 M.a2 i)
      √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) := fun i =>
    ⟨hp i, inv_pos.2 (Real.sqrt_pos.2 (hP i)), ha i, by linarith [hsm i], by
      simp only [sg]; rw [inv_pow, Real.sq_sqrt (hP i).le, one_div (_⁻¹), inv_inv, first]; ring,
      Real.sq_sqrt (by linarith [hw i])⟩
  have H := OneHint.real_near_sim (α := 2) W (by norm_num) hsm
  rw [card_place] at H
  have h1 := (lintegral_mono' H.1 (le_refl (start M D real))).trans_eq (lintegral_smul_measure _ _)
  have h2 := (lintegral_mono' H.2 (le_refl (start M D real))).trans_eq (lintegral_smul_measure _ _)
  rw [real_side M D real hsg hp1.ne' hp2.ne', sim_side M D real hsg fun i => by linarith [hsm i], smul_eq_mul] at h1 h2
  have hc : cost v * ENNReal.ofReal (Real.exp (logBand 2 2816)) ≤ .ofReal (rounding v) := by
    rw [mul_comm, cost_step, cost]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right r0_small (by positivity : (0 : ℝ) ≤ v + 1)
    push_cast
    exact this.trans_eq (by ring)
  have key := fun s A t => within M hσ s (D A t) v (fun _ => none) _ (PosDef.diagonal hP) (hv A t)
  constructor
  · refine le_trans ?_ ((mul_le_mul_right h1 (cost v)).trans (by rw [← mul_assoc]; exact mul_le_mul_left hc _))
    simp only [← mean_mul]
    exact mean_mono _ fun s _ => mean_mono _ fun A _ => mean_mono _ fun t _ => (key s A t).1
  · refine h2.trans (le_trans ?_ (mul_le_mul_left hc _))
    rw [mul_comm (cost v), mul_assoc]
    refine mul_le_mul_right ?_ _
    simp only [whole, ← mean_mul]
    exact mean_mono _ fun s _ => mean_mono _ fun A _ => mean_mono _ fun t _ => (key s A t).2

theorem bridged_le_one (M : Machine) (p : Pl) : ∀ T b V, bridged M p T b V ≤ 1 := by
  induction p with
  | ret a => intro T b V; rw [bridged]; split_ifs <;> simp
  | draw p k ih => intro T b V; exact mean_le _ fun x _ => ih x T b V
  | ask x k ih =>
    intro T b V
    rcases x with y | x
    · rw [bridged]
      cases hT : T y with
      | some o => exact ih o T b V
      | none => exact mean_le _ fun o _ => ih o _ b V
    · rw [bridged_hint]
      split_ifs with hx
      · exact (lintegral_mono fun u => mean_le _ fun z _ => ih _ _ _ _).trans_eq (by simp)
      · exact ih none T b V
theorem lift_le_one (M : Machine) (D A f b) : M.lift D A f b ≤ 1 := mean_le _ fun _ _ => bridged_le_one M _ _ _ _

open Ladder in
theorem measurable_lift {M : Machine} (F : M.Fits) (D A b) : Measurable fun f : Reals => M.lift D A f b := by
  have hs : ∀ i, √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) ≠ 0 := by
    obtain ⟨-, -, -, -, -, w1, w2⟩ := F
    rintro (i | i) <;> exact (Real.sqrt_pos.2 (by simp only [perBlock, Sum.elim_inl, Sum.elim_inr]; linarith)).ne'
  have me : ∀ i, Measurable fun f : Reals => Sum.elim f.1 f.2 i := by
    rintro (i | i); exacts [(measurable_pi_apply i).comp measurable_fst, (measurable_pi_apply i).comp measurable_snd]
  simp only [Machine.lift, mean_around hs, lintegral_countable', D_singleton]
  refine Measurable.tsum fun z => Measurable.mul ((measurable_bridged M _ _ _).comp ?_) ?_
  · exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => (measurable_const.sub (me i)).div_const _)
  · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dpm _ _).comp (me i))

open Ladder
/-- The probability with which the reduction accepts the sample b. -/
def accepts (M : Machine) (D : Hinted Prop) (A : Mat) (b : Vec 6 Fq) : ℝ≥0∞ := ∫⁻ e,
  mean (restAt M.a1 M.a2 (-fraction e)) fun ν => M.lift D A (fraction e) (b + image A ν) ∂(normal 5 M.a1).prod (normal 6 M.a2)
theorem accepts_le_one (M D A b) : accepts M D A b ≤ 1 :=
  (lintegral_mono fun _ => mean_le _ fun _ _ => lift_le_one ..).trans_eq (by simp)
theorem measurable_inner {M : Machine} (F : M.Fits) (D A b) :
    Measurable fun e : Reals => mean (restAt M.a1 M.a2 (-fraction e)) fun ν => M.lift D A (fraction e) (b + image A ν) := by
  have h1 : M.a1 ≠ 0 := by linarith [F.2.1]
  have h2 : M.a2 ≠ 0 := by linarith [F.2.2.1]
  have m0 (F : Reals → ℝ≥0∞) (hF : Measurable F) : Measurable fun e : Reals => F (-fraction e) :=
    hF.comp measurable_fraction.neg
  have m1 : ∀ ν, Measurable fun e : Reals => restAt M.a1 M.a2 (-fraction e) ν := fun ν =>
    m0 (fun u => restAt M.a1 M.a2 u ν) (ShortLived.measurable_restAt h1 h2 ν)
  have m2 : ∀ ν, Measurable fun e : Reals => M.lift D A (fraction e) (b + image A ν) := fun ν =>
    (measurable_lift F D A _).comp measurable_fraction
  exact Measurable.tsum fun ν => (m1 ν).mul (m2 ν)
theorem tsum_opened {M : Machine} (F : M.Fits) {g : Pair × Pair → Copy → ℝ≥0∞} (hg : ∀ x, Measurable (g x)) :
    ∑' x, ∫⁻ V, g x V ∂M.opened x = ∫⁻ e, mean (M.rest e) (fun a => mean (M.wide e) fun c => g (a, c) (M.copy c e))
      ∂(normal 5 M.a1).prod (normal 6 M.a2) := by
  have h1 : M.a1 ≠ 0 := by linarith [F.2.1]
  have h2 : M.a2 ≠ 0 := by linarith [F.2.2.1]
  have hs : ∀ i, √(perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2) ≠ 0 := by
    obtain ⟨-, -, -, -, -, w1, w2⟩ := F
    rintro (i | i) <;> exact (Real.sqrt_pos.2 (by simp only [perBlock, Sum.elim_inl, Sum.elim_inr]; linarith)).ne'
  have me : ∀ i, Measurable fun e : Reals => Sum.elim (fracPart e).1 (fracPart e).2 i := by
    rintro (i | i)
    exacts [((measurable_pi_apply i).comp measurable_fst).comp measurable_fraction,
      ((measurable_pi_apply i).comp measurable_snd).comp measurable_fraction]
  have m1 : Meas M.rest := Meas.comp (κ := restAt M.a1 M.a2) (ShortLived.measurable_restAt h1 h2) measurable_fraction.neg
  have m2 : Meas M.wide := (meas_around hs).comp (u := fun e => WithLp.toLp 2 (Sum.elim (fracPart e).1 (fracPart e).2))
    ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval me))
  exact tsum_two _ m1 m2 (fun j => (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => (measurable_const.sub (me i)).div_const _)) hg
theorem hasSum_opened {M : Machine} (F : M.Fits) : HasSum (fun x => M.opened x Set.univ) 1 := by
  have t := tsum_opened F (g := fun _ _ => 1) fun _ => measurable_const
  simp only [lintegral_const, one_mul, mean_const] at t
  rw [measure_univ] at t
  exact t ▸ ENNReal.summable.hasSum
/-- The program accepts with the probability accepts. -/
theorem win_toMlwe {M : Machine} (F : M.Fits) (D : Hinted Prop) (a : Rho × Mat) (b : Vec 6 Fq) :
    win H (M.toMlwe D a b) (fun _ => none) = accepts M D a.2 b := by
  refine (win_sample_bind H M.opening _ _).trans ?_
  have t (x : Pair × Pair) : M.opening x * win H (beside M.answer (D a.2 (b + image a.2 (x.1 + x.2)))
      (M.first, (M.opened x Set.univ)⁻¹ • M.opened x)) (fun _ => none) =
      ∫⁻ V, bridged M (D a.2 (b + image a.2 (x.1 + x.2))) (fun _ => none) M.first V ∂M.opened x := by
    have e : M.opening x = M.opened x Set.univ := by
      unfold Machine.opening; rw [dif_pos (hasSum_opened F)]; rfl
    rw [e, beside_eq, win_fst]
    refine term _ _ _ (fun h0 h1 => ?_)
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((hasSum_opened F).tsum_eq ▸ ENNReal.le_tsum (f := fun b => M.opened b Set.univ) x))
    have := mass_one h0 h1
    exact wins_serve M _ _ _ _
  refine (tsum_congr t).trans ((tsum_opened F fun _ => measurable_bridged M _ _ _).trans ?_)
  refine lintegral_congr fun e => ?_
  simp only [Machine.lift, Machine.rest, Machine.wide, Machine.copy, HintMlwe.image_add, add_assoc]
  rfl
theorem oneSample : OneSample := fun M F D a b => by
  rw [World.Pr, pr_eq]
  exact congrArg ENNReal.toReal ((mean_pure (fun _ => none) fun T => win H (M.toMlwe D a b) T).trans (win_toMlwe F D a b))
theorem pr_toMlwe {M : Machine} (F : M.Fits) (D : Hinted Prop) {β : Type} (χ : PMF β) (g : Mat → β → Vec 6 Fq) :
    World.rom.Pr (World.rom.matrix >>= fun a => sample χ >>= fun s => M.toMlwe D a (g a.2 s)) =
      (mean (unif Mat) fun A => mean χ fun s => accepts M D A (g A s)).toReal := by
  rw [World.Pr, pr_eq]
  congr 1
  refine (mean_pure (fun _ => none) fun T => win H (World.rom.matrix >>= fun a => sample χ >>= fun s => M.toMlwe D a (g a.2 s)) T).trans ?_
  refine (win_sample_bind _ (unif (Rho × Mat)) _ _).trans ?_
  refine (tsum_congr fun a => congrArg _ ((win_sample_bind H χ _ _).trans
    (tsum_congr fun s => congrArg _ (win_toMlwe F D a _)))).trans ?_
  exact (mean_unif_prod fun a : Rho × Mat => mean χ fun s => accepts M D a.2 (g a.2 s)).trans
    (mean_const (unif Rho) (mean (unif Mat) fun A => mean χ fun s => accepts M D A (g A s)))
theorem mlwe_eq {M : Machine} (F : M.Fits) (D : Hinted Prop) : World.rom.mlwe65 (M.toMlwe D) =
    (mean (unif Mat) fun A => mean Stock.key fun s => accepts M D A (image A s)).toReal -
      (mean (unif Mat) fun A => mean (unif _) (accepts M D A)).toReal := by
  rw [← pr_toMlwe F D Stock.key image, ← pr_toMlwe F D (unif _) fun _ t => t]
  rfl
theorem run_true {M : Machine} (F : M.Fits) (D : Hinted Prop) : run M D True ≤ .ofReal (splitting M.a1 M.a2) *
    mean (unif Mat) fun A => mean Stock.key fun s => accepts M D A (image A s) := by
  have := normal_fraction₂ (a1 := M.a1) (a2 := M.a2) (by linarith [F.2.1]) (by linarith [F.2.2.1])
    (fun f s => mean (unif Mat) fun A => M.lift D A f (image A s)) fun s =>
      Bridged.measurable_mean _ fun A => measurable_lift F D A _
  simp only [run, shown, if_true, mean_pure']
  refine this.trans_le ?_
  simp only [accepts]
  rw [mean_congr _ fun A _ => (lintegral_mean _ _ fun s => measurable_inner F D A (image A s)).symm,
    ← lintegral_mean _ _ fun A => Bridged.measurable_mean _ fun s => measurable_inner F D A (image A s),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  refine ((ratioLe_gaussAt F.2.1 F.2.2.1 (-fraction e)).mean_le _).trans (mul_le_mul_right (le_of_eq ?_) _)
  simp only [conv, mean_bind', mean_pure', HintMlwe.image_add]
  exact (mean_congr _ fun s _ => mean_comm ..).trans (mean_comm ..)
theorem run_false {M : Machine} (F : M.Fits) (D : Hinted Prop) :
    (mean (unif Mat) fun A => mean (unif _) (accepts M D A)) = run M D False := by
  simp only [run, shown, if_false]
  unfold accepts
  rw [mean_congr _ fun A _ => (lintegral_mean _ _ fun b => measurable_inner F D A b).symm,
    ← lintegral_mean _ _ fun A => Bridged.measurable_mean _ fun b => measurable_inner F D A b]
  refine lintegral_congr fun e => mean_congr _ fun A _ => ?_
  rw [mean_comm]
  exact (mean_congr _ fun ν _ => (mean_unif_equiv (Equiv.addRight (image A ν)) _)).trans (mean_const _ _)

end Flurry.Bridged

namespace Flurry
open Bridged

theorem bridge : Bridge := by
  intro M F D v hv
  have top : ∀ real, whole M D real ≠ ⊤ := fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (whole_le_one ..)
  have hc : 0 ≤ rounding v := (Real.exp_pos _).le
  have hk : 0 ≤ splitting M.a1 M.a2 := (Real.exp_pos _).le
  have hS : (mean (unif Mat) fun A => mean Stock.key fun s => accepts M D A (image A s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => accepts_le_one ..)
  have c1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS))
    ((sides F D hv True).1.trans (mul_le_mul_right (run_true F D) _))
  have c2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (top _)) (sides F D hv False).2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hk] at c1 c2
  rw [chance_eq M F.1, chance_eq M F.1, mlwe_eq F, run_false F]
  refine c1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hk) hc

end Flurry
