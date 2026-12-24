import Moulin.Proof.Gauss.Core.Dom
import Moulin.Proof.Lines.Chain.BridgeTree
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Trees
open Classical MeasureTheory ProbabilityTheory Shared.Mldsa Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Common Shared.Gauss.Core
open scoped ENNReal

abbrev I : Type := unitInterval

theorem exists_pick {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) :
    ∃ f : O → I → ℕ, Measurable (Function.uncurry f) ∧ ∀ o, volume.map (f o) = (κ o).toMeasure := by
  let k : Kernel O ℕ := ⟨fun o => (κ o).toMeasure, Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [PMF.toMeasure_apply _ hs]
    refine Measurable.tsum fun n => ?_
    by_cases h : n ∈ s
    · simpa [Set.indicator_of_mem h] using hκ n
    · simp [Set.indicator_of_notMem h]⟩
  have : IsMarkovKernel k := ⟨fun o => inferInstanceAs (IsProbabilityMeasure (κ o).toMeasure)⟩
  exact k.exists_measurable_map_eq_unitInterval
def pick {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) : O → I → ℕ :=
  (exists_pick hκ).choose
theorem pick_meas {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) :
    Measurable fun p : I × O => pick hκ p.2 p.1 := (exists_pick hκ).choose_spec.1.comp measurable_swap
theorem pick_law {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) (ν : Measure O)
    [IsProbabilityMeasure ν] : (volume.prod ν).map (fun p : I × O => pick hκ p.2 p.1) = (Chain.mix ν κ).toMeasure := by
  refine Measure.ext_of_singleton fun n => ?_
  have s := measurableSet_singleton n
  rw [Measure.map_apply (pick_meas hκ) s, Measure.prod_apply_symm (pick_meas hκ s), PMF.toMeasure_apply_singleton _ _ s,
    mix_apply ν hκ]
  refine lintegral_congr fun o => ?_
  rw [← PMF.toMeasure_apply_singleton _ _ s, ← (exists_pick hκ).choose_spec.2 o,
    Measure.map_apply (exists_pick hκ).choose_spec.1.of_uncurry_left s]
  rfl

theorem avg_run_succ {X : Type} (Q : X → PMF X) (x : X) (T : ℕ) (φ : X → ℝ≥0∞) :
    Common.avg (WhiteoutG.run Q (.pure x) (T + 1)) φ = Common.avg (Q x) fun y => Common.avg (WhiteoutG.run Q (.pure y) T) φ := by
  induction T generalizing φ with
  | zero => simp only [WhiteoutG.run, avg_bind', avg_pure]
  | succ T ih => rw [WhiteoutG.run, avg_bind', ih]; simp only [WhiteoutG.run, avg_bind']
end Moulin.Proof.Lines.Trees
