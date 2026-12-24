import Rime.Proof.Lemmas.CommitReveal.EPt
import Rime.Proof.Lemmas.Gaussian.HintEasyDG
open Rime.Lemmas.Binding Rime.Lemmas.CommitReveal Rime.Lemmas.Hints

open scoped ENNReal BigOperators Classical
open MeasureTheory

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (DG)
open Rime.Lemmas.GadgetBinding (prodPMF)
open Rime.Lemmas.Renyi.Resp (e1)

section sums
variable {Ω X : Type} [Fintype X] (P : PMF Ω) (φ : Ω → X)

theorem sum_map_eq_one : ∑ x, P.map φ x = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional X)]; exact PMF.tsum_coe _

theorem Flat.card_mul_le {e : ℝ≥0∞} (hf : Flat P φ e) (x : X) :
    (Fintype.card X : ℝ≥0∞) * P.map φ x ≤ e := by
  calc (Fintype.card X : ℝ≥0∞) * P.map φ x = ∑ _x' : X, P.map φ x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ x', e * P.map φ x' := Finset.sum_le_sum fun x' _ => hf x x'
    _ = e := by rw [← Finset.mul_sum, sum_map_eq_one, mul_one]

theorem Flat.one_le {e : ℝ≥0∞} (hf : Flat P φ e) (x : X) :
    1 ≤ e * ((Fintype.card X : ℝ≥0∞) * P.map φ x) := by
  calc (1 : ℝ≥0∞) = ∑ x', P.map φ x' := (sum_map_eq_one P φ).symm
    _ ≤ ∑ _x' : X, e * P.map φ x := Finset.sum_le_sum fun x' _ => hf x' x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem Flat.le_div {e : ℝ≥0∞} (hf : Flat P φ e) (x : X) :
    P.map φ x ≤ e * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hc0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by
    have : Nonempty X := ⟨x⟩; simp
  have hct : (Fintype.card X : ℝ≥0∞) ≠ ∞ := by simp
  calc P.map φ x = (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card X : ℝ≥0∞) * P.map φ x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ ≤ (Fintype.card X : ℝ≥0∞)⁻¹ * e := by gcongr; exact hf.card_mul_le P φ x
    _ = _ := mul_comm _ _

theorem Flat.inv_le {e : ℝ≥0∞} (hf : Flat P φ e) (x : X) :
    (Fintype.card X : ℝ≥0∞)⁻¹ ≤ e * P.map φ x := by
  have hc0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by
    have : Nonempty X := ⟨x⟩; simp
  have hct : (Fintype.card X : ℝ≥0∞) ≠ ∞ := by simp
  calc (Fintype.card X : ℝ≥0∞)⁻¹ = (Fintype.card X : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Fintype.card X : ℝ≥0∞)⁻¹ * (e * ((Fintype.card X : ℝ≥0∞) * P.map φ x)) := by
        gcongr; exact hf.one_le P φ x
    _ = e * P.map φ x * ((Fintype.card X : ℝ≥0∞)⁻¹ * Fintype.card X) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]
end sums

theorem one_sub_mul_one_add_le (ε : ℝ≥0∞) : (1 - ε) * (1 + ε) ≤ 1 := by
  rcases le_or_gt ε 1 with h | h
  · calc (1 - ε) * (1 + ε) = (1 - ε) + (1 - ε) * ε := by ring
      _ ≤ (1 - ε) + 1 * ε := by gcongr; exact tsub_le_self
      _ = 1 := by rw [one_mul, tsub_add_cancel_of_le h]
  · rw [tsub_eq_zero_of_le h.le, zero_mul]; exact zero_le_one

theorem DG_map_apply {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (Ab : (ι → ℤ) →+ G) (s m : ι → ℝ) (hs : ∀ i, 0 < s i) (x : G) :
    (DG s m).map Ab x =
      ENNReal.ofReal (cosetSum Ab s m x / Ent.Zc s m) := by
  rw [← Ent.coset_mass Ab hs m x, DG_eq_Dpmf s m hs, PMF.map_apply]
  have hm : MeasurableSet {z : ι → ℤ | Ab z = x} := (Set.to_countable _).measurableSet
  have := (Dpmf s m hs).toMeasure_apply hm
  unfold Dpmf at this ⊢
  rw [Measure.toPMF_toMeasure] at this
  rw [this]
  refine tsum_congr fun z => ?_
  by_cases hz : Ab z = x
  · rw [if_pos hz.symm, Set.indicator_of_mem (by exact hz)]
  · rw [if_neg (Ne.symm hz), Set.indicator_of_notMem (by exact hz)]

theorem flat_DG {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] (Ab : (ι → ℤ) →+ G)
    (s s' m : ι → ℝ) (ε : ℝ) (hA : Function.Surjective Ab) (hs : ∀ i, 0 < s i ∧ s i ≤ s' i) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hg : Good Ab s ε) : Flat (DG s' m) Ab (ENNReal.ofReal (e1 ε)) := by
  have hs' : ∀ i, 0 < s' i := fun i => (hs i).1.trans_le (hs i).2
  have hε := (Ent.eps_anti Ab (fun i => (hs i).1) fun i => (hs i).2).trans hg
  intro x x'
  have hZ := Ent.Zc_pos hs' m
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 := (cosetSum_mem hA hs' hε0 hε m x).2
  have h2 := (cosetSum_mem hA hs' hε0 hε m x').1
  have hpos : 0 < 1 - ε := by linarith
  have he : 0 ≤ e1 ε := by unfold e1; positivity
  rw [DG_map_apply Ab s' m hs', DG_map_apply Ab s' m hs', ← ENNReal.ofReal_mul he]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  calc cosetSum Ab s' m x ≤ (1 + ε) / Fintype.card G := h1
    _ = e1 ε * ((1 - ε) / Fintype.card G) := by unfold e1; field_simp
    _ ≤ _ := by gcongr

theorem flat_mix {M X : Type} [AddCommGroup M] [AddCommGroup X] (Ab : M →+ X) (Px Pg : PMF M) (o : X)
    (e : ℝ≥0∞) (hf : Flat Px Ab e) : Flat (prodPMF Px Pg) (fun w => Ab (w.1 + w.2) + o) e := by
  have key : ∀ y, (prodPMF Px Pg).map (fun w => Ab (w.1 + w.2) + o) y =
      ∑' g, Pg g * Px.map Ab (y - o - Ab g) := by
    intro y
    rw [PMF.map_apply, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun g => ?_
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    rw [GadgetBinding.prodPMF_apply]
    have : (y = Ab (r + g) + o) ↔ (y - o - Ab g = Ab r) := by
      rw [map_add]
      constructor
      · intro h; rw [h]; abel
      · intro h; rw [← h]; abel
    by_cases h : y - o - Ab g = Ab r
    · rw [if_pos (this.2 h), if_pos h, mul_comm]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]
  intro x x'
  rw [key, key, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun g => ?_
  calc Pg g * Px.map Ab (x - o - Ab g) ≤ Pg g * (e * Px.map Ab (x' - o - Ab g)) := by gcongr; exact hf _ _
    _ = _ := by ring

theorem flatFacts_holds : FlatFacts := by
  refine ⟨fun ι G _ _ _ _ Ab s s' m ε hA hs hε0 hε1 hg => flat_DG Ab s s' m ε hA hs hε0 hε1 hg,
    fun M X _ _ Ab Px Pg o e hf => flat_mix Ab Px Pg o e hf, ?_, ?_⟩
  · intro Ω X _ _ P φ e _ hf x
    rw [PMF.uniformOfFintype_apply]
    exact ⟨hf.le_div P φ x, hf.inv_le P φ x⟩
  · intro Ω X _ _ P φ ε hf x
    have hc0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := by simp
    have hct : (Fintype.card X : ℝ≥0∞) ≠ ∞ := by simp
    refine ⟨?_, hf.le_div P φ x⟩
    have h1 := hf.one_le P φ x
    have : 1 - ε ≤ (Fintype.card X : ℝ≥0∞) * P.map φ x :=
      calc 1 - ε = (1 - ε) * 1 := (mul_one _).symm
        _ ≤ (1 - ε) * ((1 + ε) * ((Fintype.card X : ℝ≥0∞) * P.map φ x)) := by gcongr
        _ = (1 - ε) * (1 + ε) * ((Fintype.card X : ℝ≥0∞) * P.map φ x) := by ring
        _ ≤ 1 * ((Fintype.card X : ℝ≥0∞) * P.map φ x) := by gcongr; exact one_sub_mul_one_add_le ε
        _ = _ := one_mul _
    calc (1 - ε) * (Fintype.card X : ℝ≥0∞)⁻¹ ≤
          (Fintype.card X : ℝ≥0∞) * P.map φ x * (Fintype.card X : ℝ≥0∞)⁻¹ := by gcongr
      _ = P.map φ x := by rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

end Rime.Lemmas.GaussianHints
