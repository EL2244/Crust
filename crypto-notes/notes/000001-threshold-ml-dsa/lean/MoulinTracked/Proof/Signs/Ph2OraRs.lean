import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs.Ora

open MoulinTracked.Proof.Signs

variable {A B G : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G]

theorem pi_resample {I : Type} [Fintype I] [DecidableEq I] (ν : Measure G) [IsProbabilityMeasure ν] (u : I) :
    ((Measure.pi fun _ : I => ν).prod ν).map (fun p : (I → G) × G => Function.update p.1 u p.2) =
      Measure.pi fun _ : I => ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have e : (fun p : (I → G) × G => Function.update p.1 u p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s u Set.univ)) ×ˢ s u := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h u⟩
      by_cases hi : i = u
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = u
      · subst hi; simpa using h2
      · simpa [hi] using h1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (mem_univ u),
    ← Finset.mul_prod_erase _ (fun i => ν (s i)) (mem_univ u), Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

end MoulinTracked.Proof.Signs.Ora
