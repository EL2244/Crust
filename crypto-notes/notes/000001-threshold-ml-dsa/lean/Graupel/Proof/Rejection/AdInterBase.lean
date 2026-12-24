import Graupel.Proof.Rejection.AdDefs
import Graupel.Proof.Rejection.BlockDens
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.Inter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V : Type} [Countable V] {Y : Layout ι J}

lemma nI_eq_k1 {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    nI ρ A j b y x = ∏ i ∈ Y.I j, LawG.k1 (1 - ρ ^ 2) ((x + A.v j b) i) (y i) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  unfold nI
  refine prod_congr rfl fun i _ => ?_
  have h := LawG.k1_mul hφ ((x + A.v j b) i) (y i)
  have hp : 0 < n1 1 (y i) := by unfold n1; positivity
  have e : y i - A.v j b i - x i = y i - (x + A.v j b) i := by rw [Pi.add_apply]; ring
  rw [div_eq_iff hp.ne', e]
  unfold n1
  rw [← h]; ring

lemma nI_pos {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    0 < nI ρ A j b y x := by
  rw [nI_eq_k1 hρ]
  exact prod_pos fun i _ => LawG.k1_pos (by linarith) _ _

lemma nI_congr (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) {y y' : ι → ℝ} (x : ι → ℝ)
    (h : ∀ i ∈ Y.I j, y i = y' i) : nI ρ A j b y x = nI ρ A j b y' x := by
  unfold nI; exact prod_congr rfl fun i hi => by rw [h i hi]

lemma nI_mask (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    nI ρ A j b (Graupel.Rejection.Abstract.restrict (Y.I j) y) x = nI ρ A j b y x :=
  nI_congr ρ A j b x fun i hi => by simp [Graupel.Rejection.Abstract.restrict, hi]

lemma nI_merge (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) (y z x : ι → ℝ) :
    nI ρ A j b (merge (Y.I j) y z) x = nI ρ A j b z x :=
  nI_congr ρ A j b x fun i hi => by simp [merge, hi]

lemma measurable_nI {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (x : ι → ℝ) :
    Measurable fun y => nI ρ A j b y x := by
  simp only [nI_eq_k1 hρ]
  exact Finset.measurable_prod _ fun i _ => (LawG.measurable_k1 _ _).comp (measurable_pi_apply i)

lemma merge_mask (T : Finset ι) (y z : ι → ℝ) : merge T y (Graupel.Rejection.Abstract.restrict T z) = merge T y z := by
  funext i; by_cases hi : i ∈ T <;> simp [merge, Graupel.Rejection.Abstract.restrict, hi]

lemma measurable_mask' (T : Finset ι) : Measurable (Graupel.Rejection.Abstract.restrict T) := LawG.measurable_mask T

lemma nused_eq_zero (d : Dst J V) : nused d = 0 ↔ ∀ j, d j = none := by
  unfold nused
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

lemma meas_countable {α D Z γ' : Type} [MeasurableSpace α] [Countable D] [MeasurableSpace Z]
    [MeasurableSpace γ'] {S : α → D} (hS : ∀ d, MeasurableSet {x | S x = d}) {Yf : α → Z}
    (hY : Measurable Yf) {f : D → Z → γ'} (hf : ∀ d, Measurable (f d)) :
    Measurable fun x => f (S x) (Yf x) := by
  intro T hT
  have e : (fun x => f (S x) (Yf x)) ⁻¹' T = ⋃ d, {x | S x = d} ∩ Yf ⁻¹' (f d ⁻¹' T) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨S x, rfl, h⟩, by rintro ⟨d, rfl, h⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun d => (hS d).inter (hY (hf d hT))

instance : Countable (Dst J V) := inferInstanceAs (Countable (J → Option (V × Bool)))

end Mldsa.LawG.Ad.Inter
