import Glaze.Proof.Lack
import Glaze.Proof.Cheaters

/-! # Glaze, lemma 9 (b): the mean of the lack over the cheaters' coins -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

/-- `δ'(a)` is a constant times `e^{-λ a}`. -/
lemma lackHigh_eq (n : ℕ) (s Λ W lam a : ℝ) : lackHigh n s Λ W lam a = lackHigh n s Λ W lam 0 * exp (-lam * a) := by
  rw [lackHigh, lackHigh, mul_assoc, ← integral_mul_const]
  congr 2; funext x; rw [← exp_add]; congr 1; ring

lemma convexOn_exp_mul (t : ℝ) : ConvexOn ℝ univ fun a : ℝ => exp (t * a) := by
  simpa [Function.comp_def] using convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ t)

lemma lackHigh_convex (n : ℕ) (s Λ W lam : ℝ) : ConvexOn ℝ univ (lackHigh n s Λ W lam) := by
  have := (convexOn_exp_mul (-lam)).smul (lackHigh_nonneg n s Λ W lam 0)
  refine this.congr fun a _ => ?_
  rw [lackHigh_eq n s Λ W lam a]; rfl

lemma lackHigh_anti (n : ℕ) (s Λ W : ℝ) {lam : ℝ} (hl : 0 < lam) : Antitone (lackHigh n s Λ W lam) := fun a b h => by
  rw [lackHigh_eq n s Λ W lam a, lackHigh_eq n s Λ W lam b]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (lackHigh_nonneg _ _ _ _ _ _)

/-- A continuous function of a bounded measurable value is integrable. -/
lemma integrable_comp_bounded {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ ω, |g ω| ≤ b) : Integrable (fun ω => f (g ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp hg).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC _ (abs_le.1 (hb ω)))

theorem meanLack : MeanLack := by
  intro N n k m table s Λ W lam γ T _ τ _ rot I _ _ _ _ _ lo hi B ε βmax dir key idx β hN ht hl hγ hconv hHaar hrot hB
    hlh hdk hβ top bottom free
  have := unif_prob I
  have hE : Measurable fun p : ℝ × I => excess (lo p.2) (hi p.2) p.1 := by
    unfold excess; exact Measurable.sub ((measurable_of_finite hi).comp measurable_snd |>.mul (by fun_prop))
      ((measurable_of_finite lo).comp measurable_snd |>.mul (by fun_prop))
  have hξ : ∀ i, Measurable fun t : Fin m → T × I => ⟪key i, rot (t i).1 (dir i)⟫ := fun i =>
    (hrot.comp ((measurable_fst.comp (measurable_pi_apply i)).prodMk measurable_const)).const_inner
  have hj : ∀ i, Measurable fun t : Fin m → T × I => idx i + (t i).2 := fun i =>
    (measurable_of_finite _).comp (measurable_snd.comp (measurable_pi_apply i))
  have mt : Measurable top := Finset.measurable_sum _ fun i _ =>
    measurable_const.add (measurable_const.mul (hE.comp ((hξ i).neg.prodMk (hj i))))
  have mb : Measurable bottom := Finset.measurable_sum _ fun i _ =>
    measurable_const.sub (measurable_const.mul (hE.comp ((hξ i).prodMk (hj i))))
  have hhi : ∀ j, 0 ≤ hi j := fun j => (hlh j).1.trans (hlh j).2
  have bξ : ∀ i (t : T), |⟪key i, rot t (dir i)⟫| ≤ B := fun i t => by
    have := abs_real_inner_le_norm (key i) (rot t (dir i))
    rwa [LinearIsometryEquiv.norm_map, (hdk i).1, (hdk i).2, mul_one] at this
  have bE : ∀ (i : Fin m) (j : I) (x : ℝ), |x| ≤ B → |β i * excess (lo j) (hi j) x| ≤ βmax * ((∑ j, hi j) * B) :=
    fun i j x hx => by
      rw [abs_mul, abs_of_nonneg (hβ i).1]
      refine mul_le_mul (hβ i).2 ((abs_excess_le (hlh j).1 (hlh j).2).trans ?_) (abs_nonneg _) ((hβ i).1.trans (hβ i).2)
      exact mul_le_mul (Finset.single_le_sum (f := hi) (fun j _ => hhi j) (Finset.mem_univ j)) hx (abs_nonneg _)
        (Finset.sum_nonneg fun j _ => hhi j)
  have bt : ∀ t, |top t| ≤ ∑ _ : Fin m, (|-B ^ 2 / 2 + ε| + βmax * ((∑ j, hi j) * B)) := fun t =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (abs_add_le _ _).trans (add_le_add le_rfl (bE i _ _ (by rw [abs_neg]; exact bξ i _))))
  have bb : ∀ t, |bottom t| ≤ ∑ _ : Fin m, (|-B ^ 2 / 2 - ε| + βmax * ((∑ j, hi j) * B)) := fun t =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (abs_sub _ _).trans (add_le_add le_rfl (bE i _ _ (bξ i _))))
  have c3 : ConvexOn ℝ univ fun a : ℝ => γ * exp a := by simpa using convexOn_exp.smul hγ
  have m3 : Monotone fun a : ℝ => γ * exp a := fun a b h => mul_le_mul_of_nonneg_left (exp_le_exp.2 h) hγ
  have c2 := lackHigh_convex n s Λ W lam
  have i1 := integrable_comp_bounded (Measure.pi fun _ : Fin m => τ.prod (unif I)) (continuous_of_convexOn hconv) mt bt
  have i2 := integrable_comp_bounded (Measure.pi fun _ : Fin m => τ.prod (unif I)) (continuous_of_convexOn c2) mb bb
  have i3 := integrable_comp_bounded (Measure.pi fun _ : Fin m => τ.prod (unif I)) (continuous_of_convexOn c3) mt bt
  have i12 : Integrable (fun t => lackLow N table s Λ (top t) + lackHigh n s Λ W lam (bottom t))
      (Measure.pi fun _ : Fin m => τ.prod (unif I)) := i1.add i2
  have key' := fun f hf => cheaters k m T τ rot I lo hi B ε βmax dir key idx β f hHaar hrot hB hlh hdk hβ hf
  have two := add_le_add ((key' _ hconv).1 (lackLow_mono hN ht s Λ)) ((key' _ c2).2 (lackHigh_anti n s Λ W hl))
  constructor
  · rw [integral_add i12 i3, integral_add i1 i2]
    exact add_le_add two ((key' _ c3).1 m3)
  · refine (lintegral_mono fun t => (lack N n table s Λ W lam (top t) (bottom t) hN ht hl).2.2).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i12
      (Filter.Eventually.of_forall fun t => add_nonneg (lackLow_nonneg ..) (lackHigh_nonneg ..)), integral_add i1 i2]
    exact ENNReal.ofReal_le_ofReal two

end Glaze.Proof
