import Ml87.Glaze.Centred.Game.Proof.Premises.Shells
import Ml87.Glaze.Centred.Game.Proof.Premises.Grid
import Ml87.Glaze.JointTest.Proof.Looks
import Ml87.Glaze.Centred.JointTest.Proof.Steering
-- A copy of `Glaze.Centred.Game.Proof.Premises.Masses` at the constants of ML-DSA-87.
/-! # The masses of one attempt as integrals -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

section Shown
variable {X β : Type} [MeasurableSpace X] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] {f : X → β}
  {φ : β → X → ℝ≥0∞}
theorem measurable_at (hf : Measurable f) (hφ : ∀ b, Measurable (φ b)) : Measurable fun x => φ (f x) x := by
  simpa only [mean_pure'] using measurable_mean (k := fun x => (pure (f x) : PMF β)) (φ := fun x b => φ b x) (measurable_pure hf) hφ
/-- A value that is computed from the secret and shown: a mean of integrals under the posterior is one integral. -/
theorem mean_look_pure [Inhabited β] (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f) (hφ : ∀ b, Measurable (φ b))
    {K : β × Measure X → ℝ≥0∞} (hK : ∀ b ν, IsProbabilityMeasure ν → K (b, ν) = ∫⁻ x, φ b x ∂ν) :
    mean (look μ fun x => pure (f x)) K = ∫⁻ x, φ (f x) x ∂μ := by
  rw [mean_congr _ fun r hr => hK r.1 r.2 (look_prob μ (measurable_pure hf) r hr), mean_look_lintegral μ (measurable_pure hf) hφ]
  simp only [mean_pure']
end Shown
theorem measurable_round : Measurable (round : ℝ → ℤ) := by
  rw [show (round : ℝ → ℤ) = fun t => ⌊t + 1 / 2⌋ from funext round_eq]
  exact (measurable_id.add_const _).floor

variable {R : Rotation} {ρ : Row} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}
theorem measurable_latentOf (w : Twist R) : Measurable (latentOf w) :=
  (continuous_snd.smul ((R.exact w.word).continuous.comp continuous_fst)).measurable
theorem measurable_radiusOf : Measurable radiusOf := measurable_round.comp (measurable_snd.const_mul _)
theorem measurable_direction : Measurable fun (u : Vec 257) (t : Fin 257) => round (2 ^ 12 * u t) :=
  Measurable.of_eval fun t => measurable_round.comp (by fun_prop)
/-- The radius is shown in rounded form, and the latent is kept. -/
theorem mean_radius (w : Twist R) (μ : Measure (Vec 257 × ℝ)) [IsProbabilityMeasure μ] {K : ℤ → Measure (Vec 257) → ℝ≥0∞}
    {G : ℤ → Vec 257 → ℝ≥0∞} (hG : ∀ r, Measurable (G r)) (hK : ∀ r ν, IsProbabilityMeasure ν → K r ν = ∫⁻ g, G r g ∂ν) :
    mean (look (μ.map fun y => (y.2, y.2 • R.exact w.word y.1)) fun y => pure (round (2 ^ 10 * y.1))) (fun r => K r.1 (r.2.map (·.2))) =
      ∫⁻ z, G (radiusOf z) (latentOf w z) ∂μ := by
  have hf : Measurable fun y : Vec 257 × ℝ => (y.2, y.2 • R.exact w.word y.1) := measurable_snd.prodMk (measurable_latentOf w)
  have hr : Measurable fun y : ℝ × Vec 257 => round (2 ^ 10 * y.1) := measurable_round.comp (measurable_fst.const_mul _)
  have hφ (r : ℤ) : Measurable fun y : ℝ × Vec 257 => G r y.2 := (hG r).comp measurable_snd
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).2 inferInstance
  rw [mean_look_pure _ hr hφ fun r ν _ => (hK r _ ((Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance)).trans
    (lintegral_map (hG r) measurable_snd), lintegral_map (measurable_at hr hφ) hf]
  rfl
/-- Direction, indices and radius are those of one real draw. -/
theorem mean_front (w : Twist R) {K : Entry → ℤ → Measure (Vec 257) → ℝ≥0∞} {G : Entry → ℤ → Vec 257 → ℝ≥0∞}
    (hG : ∀ e r, Measurable (G e r)) (hK : ∀ e r ν, IsProbabilityMeasure ν → K e r ν = ∫⁻ g, G e r g ∂ν) :
    mean (listed κ) (fun p => mean (look ((p.2.prod (within (p.1.shell w))).map fun y => (y.2, y.2 • R.exact w.word y.1))
      fun y => pure (round (2 ^ 10 * y.1))) fun r => K p.1 r.1 (r.2.map (·.2))) =
    mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z, G (entryOf κ j z) (radiusOf z) (latentOf w z) ∂source w j := by
  haveI : IsProbabilityMeasure (sphereLaw 257) := sphereLaw_prob (by norm_num)
  rw [listed, mean_unif_prod]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun j => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun j' => ?_)
  haveI := within_prob (shell_lt (j + w.shift) (j' + w.shift'))
  have m (a : Fin 257 → ℤ) : Measurable fun z : Vec 257 × ℝ => G ⟨κ, a, j, j'⟩ (radiusOf z) (latentOf w z) :=
    measurable_at (φ := fun r z => G ⟨κ, a, j, j'⟩ r (latentOf w z)) measurable_radiusOf fun r => (hG _ r).comp (measurable_latentOf w)
  have m' := measurable_at (φ := fun a z => G ⟨κ, a, j, j'⟩ (radiusOf z) (latentOf w z)) (measurable_direction.comp measurable_fst) m
  rw [mean_look_pure _ measurable_direction (fun a => (m a).lintegral_prod_right' (ν := within (shell (j + w.shift) (j' + w.shift'))))
    fun a ν _ => (mean_radius w (ν.prod (within (shell (j + w.shift) (j' + w.shift')))) (hG _) (hK _)).trans
      (lintegral_prod _ (m a).aemeasurable)]
  exact (lintegral_prod _ m'.aemeasurable).symm
theorem measurable_dithered_padded (P : Glaze.Party (15 * 256) 256) (n : ℤ) : Measurable fun g => dithered (P.padded g) n :=
  (measurable_dithered n).comp (by unfold Party.padded; fun_prop)
theorem mean_scored (ν : Measure (Vec 257)) [IsProbabilityMeasure ν] (H : ℤ → ℝ≥0∞) :
    mean (scored ρ x κ ν c) H = ∫⁻ g, mean (dithered ((partyAt ρ x κ c).padded g)) H ∂ν :=
  mean_mix ν (measurable_dithered_padded _) H
/-- The discrete values of an honest attempt are those of one real draw. -/
theorem mean_drawn (h : Honest (images A) (2⁻¹ ^ 110) (partyAt ρ x κ c)) (w : Twist R) (F : Entry × ℤ × Pair × ℤ → ℝ≥0∞) :
    mean (drawn ρ A x κ w c) F = mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z,
      mean (nonceLaw (images A) (partyAt ρ x κ c) (latentOf w z)) (fun y => mean (dithered ((partyAt ρ x κ c).padded (latentOf w z)))
        fun n => F (entryOf κ j z, radiusOf z, parts y, n)) ∂source w j := by
  have hN := measurable_nonceLaw h.2.1 h.2.2 (by norm_num)
  have hD (H : ℤ → ℝ≥0∞) : Measurable fun g => mean (dithered ((partyAt ρ x κ c).padded g)) H :=
    measurable_mean (measurable_dithered_padded _) fun _ => measurable_const
  rw [← mean_front (κ := κ) w (K := fun e r ν => mean (look ν (nonceLaw (images A) (partyAt ρ x κ c))) fun y =>
      mean (scored ρ x κ y.2 c) fun n => F (e, r, parts y.1, n))
    (G := fun e r g => mean (nonceLaw (images A) (partyAt ρ x κ c) g) fun y => mean (dithered ((partyAt ρ x κ c).padded g))
      fun n => F (e, r, parts y, n)) (fun e r => measurable_mean hN fun y => hD _) fun e r ν _ => by
    rw [mean_congr _ fun y hy => @mean_scored ρ x κ c y.2 (look_prob ν hN y hy) _, mean_look_lintegral ν hN
      (φ := fun y g => mean (dithered ((partyAt ρ x κ c).padded g)) fun n => F (e, r, parts y, n)) fun y => hD _]]
  simp only [drawn, listed, committed, mean_bind', mean_pure']
  rfl
/-- The chance of a failed proof, given the twist. -/
def failGiven (ρ : Row) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) : ℝ≥0∞ := mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ z,
  mean (dithered ((partyAt ρ 0 κ c).padded (latentOf w z))) (fun n => ind ¬ (entryOf κ j z).Proves ρ w c (radiusOf z) n) ∂source w j
theorem failure_eq (ρ : Row) (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) :
    failure ρ R κ c True = mean R.twist fun w => failGiven ρ κ w c := by
  rw [← mean_ind_true, failure, mean_bind']
  refine congrArg _ (funext fun w => ?_)
  rw [failGiven, ← mean_front (κ := κ) w (K := fun e r ν => mean (scored ρ 0 κ ν c) fun n => ind ¬ e.Proves ρ w c r n)
    (G := fun e r g => mean (dithered ((partyAt ρ 0 κ c).padded g)) fun n => ind ¬ e.Proves ρ w c r n)
    (fun e r => measurable_mean (measurable_dithered_padded _) fun _ => measurable_const) fun e r ν _ => mean_scored ν _]
  simp only [mean_bind', mean_pure']
/-- Nonce and score. -/
theorem drawn_pair (h : Honest (images A) (2⁻¹ ^ 110) (partyAt ρ x κ c)) (w : Twist R) (y : Coef) (n : ℤ) :
    (drawn ρ A x κ w c).map (·.2.2) (parts y, n) = massOf A (partyAt ρ x κ c) (spherical shells) y n := by
  have e (y' : Coef) (n' : ℤ) : ind ((parts y', n') = (parts y, n)) = ind (y' = y) * ind (n' = n) := by
    rw [← ind_and]
    exact ind_congr (Prod.ext_iff.trans (and_congr_left' (partsEquiv ℤ).injective.eq_iff))
  rw [← mean_ind_eq, mean_map, mean_drawn h, massOf,
    ← mean_source w (G := fun g => nonceLaw (images A) (partyAt ρ x κ c) g y * dithered ((partyAt ρ x κ c).padded g) n)
      ((measurable_nonceLaw h.2.1 h.2.2 (by norm_num) y).mul (measurable_dithered_padded _ n))]
  simp only [e, mean_mul, mean_mul_const, mean_ind_eq]
/-- Given any latent, the image is within the smoothing factor of a uniform one. -/
theorem image_within {P : Glaze.Party (15 * 256) 256} (h : Honest (images A) (2⁻¹ ^ 110) P) (g : Vec 257) (t : Common.Vec 8 Fq) :
    Within (.ofReal Numbers.es) (mean (nonceLaw (images A) P g) fun y => ind (image A (parts y) = t)) (inside t) := by
  have f := Proof.imageFlat _ _ _ (images A) _ P g (good_nonempty A) (by norm_num) h.2.1 h.2.2
  rw [← inside_eq] at f
  have e : mean (nonceLaw (images A) P g) (fun y => ind (image A (parts y) = t)) = (nonceLaw (images A) P g).map (images A).image t :=
    (mean_map _ (images A).image fun s => ind (s = t)).symm.trans (mean_ind_eq _ t)
  rw [e]
  exact ⟨f.1 t, f.2 t⟩
/-- Image and failure. -/
theorem drawn_fail (h : Honest (images A) (2⁻¹ ^ 110) (partyAt ρ x κ c)) (w : Twist R) (t : Common.Vec 8 Fq) :
    mean (drawn ρ A x κ w c) (fun d => ind (image A d.2.2.1 = t ∧ ¬ d.1.Proves ρ w c d.2.1 d.2.2.2)) ≤
      .ofReal Numbers.es * inside t * failGiven ρ κ w c := by
  rw [mean_drawn h, failGiven, ← mean_mul]
  refine mean_mono _ fun j _ => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))]
  refine lintegral_mono fun z => ?_
  simp only [ind_and, mean_mul, mean_mul_const]
  exact mul_le_mul_left (image_within h _ t).1 _
/-- The sum over a coset frees the score from the nonce, in both orders. -/
theorem massOf_coset {P : Glaze.Party (15 * 256) 256} (h : Honest (images A) (2⁻¹ ^ 110) P) (ν : Measure ℝ) [SFinite ν]
    (t : Common.Vec 8 Fq) (n : ℤ) : Within (.ofReal Numbers.es)
      (∑' y, if image A (parts y) = t then massOf A P (spherical ν) y n else 0) (inside t * freeMass P.len ν n) := by
  have hN := measurable_nonceLaw h.2.1 h.2.2 (by norm_num)
  have e : (∑' y, if image A (parts y) = t then massOf A P (spherical ν) y n else 0) =
      ∫⁻ g, mean (nonceLaw (images A) P g) (fun y => ind (image A (parts y) = t)) * dithered (P.padded g) n ∂spherical ν := by
    simp only [mean, ← ENNReal.tsum_mul_right]
    refine (tsum_congr fun y => ?_).trans (lintegral_tsum fun y =>
      (((hN y).mul_const (ind (image A (parts y) = t))).fun_mul (measurable_dithered_padded P n)).aemeasurable).symm
    by_cases c : image A (parts y) = t
    · simp only [if_pos c, ind_pos c, mul_one, massOf]
    · simp only [if_neg c, ind_neg c, mul_zero, zero_mul, lintegral_zero]
  rw [e, freeMass, ← lintegral_padded_spherical P h.1.2.2.1 ν (measurable_dithered n), Within, ← mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
    ← lintegral_const_mul' _ _ (PMF.apply_ne_top _ _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine lintegral_mono fun g => ?_
  · exact mul_le_mul_left (image_within h g t).1 _
  · exact (mul_le_mul_left (image_within h g t).2 _).trans_eq (mul_assoc ..)

end Glaze.Game.Prem
