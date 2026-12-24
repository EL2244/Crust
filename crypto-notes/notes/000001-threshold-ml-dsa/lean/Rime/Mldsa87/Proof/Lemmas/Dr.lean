import Rime.Mldsa87.Proof.Lemmas.Part3HintEasyOne
import Rime.Mldsa87.Proof.Lemmas.Spec
import Rime.Mldsa87.Proof.Lemmas.TokenDiscA
import Rime.Proof.Lemmas.Binding.MatHyb
import Rime.Proof.Lemmas.Gaussian.HintEasyDG
open Rime.Lemmas.Binding Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical MeasureTheory Real
open scoped ENNReal
open Rime.Lemmas.Hints
open Rime.Lemmas.Hints.H3d (pR1 realLaw_eq lintegral_ref measurable_pR pR1_nonneg)
open Rime.Lemmas.Binding (Ex Ex_eq_lintegral)
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.GaussianHints (smOf)
set_option linter.unusedSectionVars false

theorem sum_coord {p sg a : ℝ} (hp : 2 ≤ p) (hsg : 0 < sg) (ha : 0 < a) (hsq : a ^ 2 = p ^ 2 + sg ^ 2)
    (hσ : 2 * a ≤ p * sg) (h : ℝ) : Summable (fun s : ℤ => pR1 p sg s h) ∧
    ∑' s : ℤ, pR1 p sg s h ≤ (1 + delta 2) / (1 - delta 2) * phi1 a h ∧
    phi1 a h ≤ (1 + delta 2) / (1 - delta 2) * ∑' s : ℤ, pR1 p sg s h := by
  have hp0 : 0 < p := by linarith
  set σ := p * sg / a with hσd
  have hσ2 : 2 ≤ σ := by rw [hσd, le_div_iff₀ ha]; exact hσ
  have hσ0 : 0 < σ := by linarith
  have h4 : 0 < √(2 * π) := by positivity
  have h3 := theta_pos hp0 0
  set K := rho a h / (theta p 0 * (sg * √(2 * π))) with hK
  have key : ∀ s : ℤ, pR1 p sg s h = rho σ ((s : ℝ) - p ^ 2 / a ^ 2 * h) * K := by
    intro s
    have e : rho p s * rho sg (h - s) = rho σ ((s : ℝ) - p ^ 2 / a ^ 2 * h) * rho a h := by
      unfold rho
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hσsq : σ ^ 2 = p ^ 2 * sg ^ 2 / a ^ 2 := by rw [hσd]; field_simp
      rw [hσsq, hsq]
      field_simp
      ring
    unfold pR1 dpm phi1
    rw [sub_zero, div_mul_div_comm, e, hK]
    ring
  have hs : Summable fun s : ℤ => pR1 p sg s h := by
    simp only [key]; exact (summable_rho hσ0 _).mul_right K
  have ht : ∑' s : ℤ, pR1 p sg s h = theta σ (p ^ 2 / a ^ 2 * h) * K := by
    simp only [key]; rw [tsum_mul_right]; rfl
  have h1 := theta_mem (show (0 : ℝ) < 2 by norm_num) hσ2 (p ^ 2 / a ^ 2 * h)
  have h2 := theta_mem (show (0 : ℝ) < 2 by norm_num) hp 0
  have hp' := one_add_delta_pos 2
  have hq := one_sub_delta_pos (show (1 : ℝ) ≤ 2 by norm_num)
  have hr := rho_pos a h
  have hθ := theta_pos hσ0 (p ^ 2 / a ^ 2 * h)
  refine ⟨hs, ?_, ?_⟩
  · rw [ht, hK]
    calc theta σ (p ^ 2 / a ^ 2 * h) * (rho a h / (theta p 0 * (sg * √(2 * π))))
        ≤ σ * √(2 * π) * (1 + delta 2) * (rho a h / (p * √(2 * π) * (1 - delta 2) * (sg * √(2 * π)))) := by
          gcongr; exacts [h1.2, h2.1]
      _ = _ := by unfold phi1; rw [hσd]; field_simp
  · rw [ht, hK]
    calc phi1 a h = (1 + delta 2) / (1 - delta 2) *
          (σ * √(2 * π) * (1 - delta 2) * (rho a h / (p * √(2 * π) * (1 + delta 2) * (sg * √(2 * π))))) := by
          unfold phi1; rw [hσd]; field_simp
      _ ≤ _ := by gcongr; exacts [h1.1, h2.2]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_density {p sg : ι → ℝ} (hp : ∀ i, 0 < p i) (hsg : ∀ i, 0 < sg i)
    (hs : ∀ i h, Summable fun s : ℤ => pR1 (p i) (sg i) s h) : (H3d.realLaw p sg).map Prod.snd =
    volume.withDensity fun h : ι → ℝ => ENNReal.ofReal (∏ i, ∑' s : ℤ, pR1 (p i) (sg i) s (h i)) := by
  have e : ∀ h : ι → ℝ, ENNReal.ofReal (∏ i, ∑' s : ℤ, pR1 (p i) (sg i) s (h i)) =
      ∑' s : ι → ℤ, ENNReal.ofReal (∏ i, pR1 (p i) (sg i) (s i) (h i)) := fun h => by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => tsum_nonneg fun s => pR1_nonneg (hsg i) _ _]
    simp only [fun i => ENNReal.ofReal_tsum_of_nonneg (fun s => pR1_nonneg (p := p i) (hsg i) s (h i)) (hs i (h i))]
    rw [← GadgetBinding.tsum_pi_prod]
    exact tsum_congr fun s => (ENNReal.ofReal_prod_of_nonneg fun i _ => pR1_nonneg (hsg i) _ _).symm
  have hm : ∀ s : ι → ℤ, Measurable fun h : ι → ℝ => ENNReal.ofReal (∏ i, pR1 (p i) (sg i) (s i) (h i)) :=
    fun s => by
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => ?_)
      unfold pR1
      have : Measurable fun y : ι → ℝ => phi1 (sg i) (y i - s i) :=
        (continuous_phi1 _).measurable.comp (by fun_prop)
      exact this.const_mul (dpm (p i) 0 (s i))
  simp only [e]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg measurable_snd, realLaw_eq hp hsg,
    lintegral_ref (measurable_pR p sg) (g := fun x => g x.2) (hg.comp measurable_snd),
    lintegral_withDensity_eq_lintegral_mul _ (Measurable.ennreal_tsum hm) hg]
  refine (lintegral_tsum (μ := volume) fun s => ((hm s).mul hg).aemeasurable).symm.trans ?_
  exact lintegral_congr fun h => by simp only [Pi.mul_apply, ENNReal.tsum_mul_right]

theorem sum_within {p sg a : ι → ℝ} (hp : ∀ i, 2 ≤ p i) (hsg : ∀ i, 0 < sg i) (ha : ∀ i, 0 < a i)
    (hsq : ∀ i, a i ^ 2 = p i ^ 2 + sg i ^ 2) (hσ : ∀ i, 2 * a i ≤ p i * sg i) :
    Gd 0 a ≤ expo (r0 2 (Fintype.card ι)) • (H3d.realLaw p sg).map Prod.snd ∧
    (H3d.realLaw p sg).map Prod.snd ≤ expo (r0 2 (Fintype.card ι)) • Gd 0 a := by
  have c := fun i h => sum_coord (hp i) (hsg i) (ha i) (hsq i) (hσ i) h
  have he : rexp (r0 2 (Fintype.card ι)) = ∏ _i : ι, (1 + delta 2) / (1 - delta 2) := by
    rw [exp_r0 (by norm_num), Finset.prod_const, Finset.card_univ, div_pow]
  unfold expo
  rw [sum_density (fun i => by linarith [hp i]) hsg fun i h => (c i h).1, Gd_eq_withDensity _ ha,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_) <;>
    simp only [Pi.smul_apply, smul_eq_mul, phi, sub_zero] <;>
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, he, ← Finset.prod_mul_distrib] <;>
    refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
  · exact (phi1_pos (ha i) _).le
  · exact (c i _).2.2
  · exact tsum_nonneg fun s => pR1_nonneg (hsg i) _ _
  · exact (c i _).2.1

theorem r0_two_small {N : ℕ} (hN : N ≤ 3840) : r0 2 N ≤ (2 : ℝ) ^ (-99.9 : ℝ) := by
  refine (r0_mono (by norm_num) hN).trans ?_
  have h := r0_two_le
  have e : r0 2 3840 = (3840 / 2816 : ℝ) * r0 2 2816 := by unfold r0; push_cast; ring
  have h2 : (3840 / 2816 : ℝ) ≤ (2 : ℝ) ^ (0.5 : ℝ) := by
    rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hp : 0 ≤ r0 2 2816 := r0_nonneg (by norm_num) _
  calc r0 2 3840 = (3840 / 2816 : ℝ) * r0 2 2816 := e
    _ ≤ (2 : ℝ) ^ (0.5 : ℝ) * (2 : ℝ) ^ (-(100.4 : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (-99.9 : ℝ) := by rw [← Real.rpow_add (by norm_num)]; norm_num

theorem DG_toMeasure {s : ι → ℝ} (hs : ∀ i, 0 < s i) : (DG s 0).toMeasure = D s 0 := by
  rw [(dGeq_holds ι s hs).2.1, gaussPMF_toMeasure]; rfl
theorem Room.sm_pos {a a₀ : ι → ℝ} (h : Room a a₀) (i : ι) : 0 < smOf a a₀ i := by
  obtain ⟨h1, h2, h3⟩ := h i
  rcases (Real.sqrt_nonneg (a i ^ 2 - a₀ i ^ 2)).lt_or_eq with e | e
  · exact e
  · rw [← e] at h3; linarith
theorem Room.sq {a a₀ : ι → ℝ} (h : Room a a₀) (i : ι) : a i ^ 2 = a₀ i ^ 2 + smOf a a₀ i ^ 2 := by
  have := Real.sqrt_pos.1 (h.sm_pos i)
  rw [smOf, Real.sq_sqrt this.le]; ring

variable {G : Type} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] (Ab : (ι → ℤ) →+ G)
theorem measurable_round (y : G) : Measurable fun e : ι → ℝ => (H3d.frac e, y + Ab (H3d.rnd e)) :=
  H3d.measurable_frac.prodMk ((measurable_of_countable fun z => y + Ab z).comp H3d.measurable_rnd)
theorem lintegral_rounded (a a₀ : ι → ℝ) (y : G) {g : (ι → ℝ) × G → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂rounded Ab a a₀ y = ∫⁻ e, g (H3d.frac e, y + Ab (H3d.rnd e)) ∂Gd 0 (smOf a a₀) :=
  lintegral_map hg (measurable_round Ab y)

theorem real_rounded {a a₀ : ι → ℝ} (h0 : ∀ i, 0 < a₀ i) : ((DG a₀ 0).map Ab).toMeasure.bind (rounded Ab a a₀) =
    ((H3d.realLaw a₀ (smOf a a₀)).map Prod.snd).map fun e => (H3d.frac e, Ab (H3d.rnd e)) := by
  have := isProbabilityMeasure_D h0 0
  have hin : Measurable fun e : ι → ℝ => (H3d.frac e, Ab (H3d.rnd e)) :=
    H3d.measurable_frac.prodMk ((measurable_of_countable Ab).comp H3d.measurable_rnd)
  have hT := measurable_realMap (ι := ι)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun e : ι → ℝ => g (H3d.frac e, Ab (H3d.rnd e)) := hg.comp hin
  have hg2 : Measurable fun x : (ι → ℤ) × (ι → ℝ) => g (H3d.frac x.2, Ab (H3d.rnd x.2)) := hg1.comp measurable_snd
  have hg3 : Measurable fun x : (ι → ℤ) × (ι → ℝ) => g (H3d.frac (fun i => (x.1 i : ℝ) + x.2 i),
    Ab (H3d.rnd fun i => (x.1 i : ℝ) + x.2 i)) := hg2.comp hT
  rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable hg.aemeasurable,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _), lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    DG_toMeasure h0, lintegral_map hg hin, lintegral_map hg1 measurable_snd, H3d.realLaw,
    lintegral_map hg2 hT, lintegral_prod _ hg3.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_rounded Ab a a₀ _ hg]
  refine lintegral_congr fun e => ?_
  have e1 : H3d.rnd (fun i => (z i : ℝ) + e i) = z + H3d.rnd e := by
    funext i; simp [H3d.rnd]
  have e2 : H3d.frac (fun i => (z i : ℝ) + e i) = H3d.frac e := by
    funext i; simp [H3d.frac]
  simp only [e1, e2, map_add]

theorem lintegral_unif_add (c : G) (f : G → ℝ≥0∞) :
    ∫⁻ y, f (y + c) ∂(Tok.unif G).toMeasure = ∫⁻ y, f y ∂(Tok.unif G).toMeasure := by
  rw [← Ex_eq_lintegral, ← Ex_eq_lintegral]
  unfold Ex
  simp only [PMF.uniformOfFintype_apply]
  exact (Equiv.addRight c).tsum_eq fun D => (Fintype.card G : ℝ≥0∞)⁻¹ * f D

theorem rounds : Rounds := by
  intro ι G _ _ _ _ _ _ Ab a a₀ hN hR real F
  have h0 : ∀ i, 0 < a₀ i := fun i => by linarith [(hR i).1]
  have hin : Measurable fun e : ι → ℝ => (H3d.frac e, Ab (H3d.rnd e)) :=
    H3d.measurable_frac.prodMk ((measurable_of_countable Ab).comp H3d.measurable_rnd)
  have hw := sum_within (fun i => (hR i).1) hR.sm_pos (fun i => (hR i).2.1) hR.sq fun i => (hR i).2.2
  have hF : expo (r0 2 (Fintype.card ι)) ≤ F := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (r0_two_small hN))
  have e : real = _ := real_rounded Ab h0
  refine ⟨?_, ?_, ?_⟩
  · rw [e, H3d.inReal, ← Measure.map_smul _ hin.aemeasurable]
    exact Measure.map_mono (hw.1.trans (smul_mono_left _ hF)) hin
  · rw [e, H3d.inReal, ← Measure.map_smul _ hin.aemeasurable]
    exact Measure.map_mono (hw.2.trans (smul_mono_left _ hF)) hin
  · refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable hg.aemeasurable, H3d.inIdeal,
      lintegral_prod _ hg.aemeasurable, lintegral_map hg.lintegral_prod_right' H3d.measurable_frac]
    simp only [lintegral_rounded Ab a a₀ _ hg]
    have hsw : Measurable (Function.uncurry fun (y : G) (e : ι → ℝ) => g (H3d.frac e, y + Ab (H3d.rnd e))) := by
      refine measurable_from_prod_countable_right fun y => ?_
      exact hg.comp (measurable_round Ab y)
    refine (lintegral_lintegral_swap hsw.aemeasurable).trans ?_
    exact lintegral_congr fun e => lintegral_unif_add _ fun y => g (H3d.frac e, y)

theorem hints : Hints := oneHint_holds
end Rime.Lemmas.OneRound.Lat
