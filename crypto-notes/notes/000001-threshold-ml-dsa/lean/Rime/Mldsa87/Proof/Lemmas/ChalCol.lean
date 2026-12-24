import Rime.Mldsa87.Proof.Lemmas.ChalBase
import Rime.Mldsa87.Proof.Lemmas.Dr
import Rime.Proof.Lemmas.Hints.Within
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical MeasureTheory Function
open scoped ENNReal
open Rime.Lemmas.Hints
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.GaussianHints (smOf)
open Rime.Lemmas.Tokens (Wd)
set_option linter.unusedSectionVars false
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [MeasurableSpace G]
  [MeasurableSingletonClass G] (Ab : (ι → ℤ) →+ G) (w : Wd ι) (a₀ : ι → ℝ)

theorem sm_pos (i : ι) : 0 < smOf w.sS w.a i := Real.sqrt_pos.2 (by linarith [w.room i])
theorem measurable_hintMap : Measurable (H3d.mapK Ab w.sh w.a (smOf w.sS w.a)) :=
  H3d.measurable_mapK Ab w.sh w.a (sm_pos w)
theorem lintegral_column (y : G) {g : G × (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂column Ab w a₀ y = ∫⁻ e, ∫⁻ j, g (y + Ab (H3d.rnd e) + Ab j, H3d.hOf w.sh w.a (H3d.frac e) j)
      ∂D (smOf w.sS w.a) (H3d.frac e) ∂Gd 0 (smOf w.a a₀) := by
  have hK := measurable_hintMap Ab w
  rw [column, Measure.lintegral_bind hK.aemeasurable hg.aemeasurable,
    lintegral_rounded Ab _ _ _ (g := fun x => ∫⁻ z, g z ∂H3d.mapK Ab w.sh w.a (smOf w.sS w.a) x)
      ((Measure.measurable_lintegral hg).comp hK)]
  exact lintegral_congr fun e => H3d.lintegral_mapK _ _ _ _ _ hg
instance (y : G) : IsProbabilityMeasure (column Ab w a₀ y) := ⟨by
  have := fun f => isProbabilityMeasure_D (sm_pos w) f
  rw [← lintegral_one, lintegral_column Ab w a₀ y measurable_const]
  simp⟩
theorem measurable_shift (c : G) : Measurable fun x : G × (ι → ℝ) => (x.1 + c, x.2) :=
  ((measurable_of_countable fun t : G => t + c).comp measurable_fst).prodMk measurable_snd
theorem column_add (y c : G) : column Ab w a₀ (y + c) = (column Ab w a₀ y).map fun x => (x.1 + c, x.2) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg' : Measurable fun x : G × (ι → ℝ) => g (x.1 + c, x.2) := hg.comp (measurable_shift c)
  rw [lintegral_map hg (measurable_shift c), lintegral_column Ab w a₀ _ hg, lintegral_column Ab w a₀ _ hg']
  refine lintegral_congr fun e => lintegral_congr fun j => ?_
  congr 2
  show y + c + Ab (H3d.rnd e) + Ab j = y + Ab (H3d.rnd e) + Ab j + c
  abel

def trueColumn (r : ι → ℤ) : Measure (G × (ι → ℝ)) := (Gd 0 w.sh).map fun e => (Ab r, fun i => (r i : ℝ) + e i)
theorem measurable_true (r : ι → ℤ) : Measurable fun e : ι → ℝ => (Ab r, fun i => (r i : ℝ) + e i) :=
  measurable_const.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i).const_add _)
instance (r : ι → ℤ) : IsProbabilityMeasure (trueColumn Ab w r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_true Ab r).aemeasurable).2 inferInstance
theorem true_eq : (H3d.realLaw w.sS w.sh).map (Prod.map Ab id) = (DG w.sS 0).toMeasure.bind (trueColumn Ab w) := by
  have := isProbabilityMeasure_D w.sS_pos 0
  have hA : Measurable (Prod.map Ab (id : (ι → ℝ) → ι → ℝ)) := (measurable_of_countable _).prodMap measurable_id
  have hT := Binding.measurable_realMap (ι := ι)
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun x : (ι → ℤ) × (ι → ℝ) => g (Prod.map Ab id x) := hg.comp hA
  have hg2 : Measurable fun x : (ι → ℤ) × (ι → ℝ) => g (Prod.map Ab id (x.1, fun i => (x.1 i : ℝ) + x.2 i)) :=
    hg1.comp hT
  rw [lintegral_map hg hA, H3d.realLaw, lintegral_map hg1 hT, lintegral_prod _ hg2.aemeasurable,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable hg.aemeasurable, DG_toMeasure w.sS_pos]
  refine lintegral_congr fun r => ?_
  rw [trueColumn, lintegral_map hg (measurable_true Ab r)]
  rfl

theorem column_within (hN : Fintype.card ι ≤ 3840) (hR : Room w.a a₀) :
    let made := ((DG a₀ 0).map Ab).toMeasure.bind (column Ab w a₀)
    let real := (DG w.sS 0).toMeasure.bind (trueColumn Ab w)
    made ≤ expo (1 / 2 ^ 98) • real ∧ real ≤ expo (1 / 2 ^ 98) • made := by
  intro made real
  have hK := measurable_hintMap Ab w
  have hd := rounds ι G Ab w.a a₀ hN hR
  have hh := hints ι G Ab w.sS w.sh w.a hN fun i => ⟨w.sS_pos i, w.sh_pos i, w.a_pos i, w.post i, w.room i⟩
  have e : made = (((DG a₀ 0).map Ab).toMeasure.bind (rounded Ab w.a a₀)).bind
      (H3d.mapK Ab w.sh w.a (smOf w.sS w.a)) :=
    (Measure.bind_bind (measurable_of_countable _).aemeasurable hK.aemeasurable).symm
  have one : ∀ μ : Measure ((ι → ℝ) × G), ∀ᵐ x ∂μ, H3d.mapK Ab w.sh w.a (smOf w.sS w.a) x ≤
      (1 : ℝ≥0∞) • H3d.mapK Ab w.sh w.a (smOf w.sS w.a) x := fun μ => Filter.Eventually.of_forall fun x => by simp
  have b1 := bind_le_smul hK hK hd.2.1 (one _)
  have b2 := bind_le_smul hK hK hd.1 (one _)
  rw [mul_one, ← e] at b1 b2
  have h1 := hh.1
  have h2 := hh.2.1
  rw [true_eq] at h1 h2
  have hF : expo (2 ^ (-99.9 : ℝ)) * expo (2 ^ (-(98.5 : ℝ))) ≤ expo (1 / 2 ^ 98) := by
    unfold expo
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 two_small)
  constructor
  · refine Measure.le_iff'.2 fun s => (b1 s).trans ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    calc _ ≤ expo (2 ^ (-99.9 : ℝ)) * (expo (2 ^ (-(98.5 : ℝ))) * real s) := mul_le_mul_right (h2 s) _
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_left hF _
  · refine Measure.le_iff'.2 fun s => (h1 s).trans ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    calc _ ≤ expo (2 ^ (-(98.5 : ℝ))) * (expo (2 ^ (-99.9 : ℝ)) * made s) := mul_le_mul_right (b2 s) _
      _ ≤ _ := by rw [← mul_assoc, mul_comm (expo (2 ^ (-(98.5 : ℝ))))]; exact mul_le_mul_left hF _
end Rime.Lemmas.OneRound.Lat
