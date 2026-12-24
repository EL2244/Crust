import LowerBounds.Reject.Talk.Calls.Statement
import LowerBounds.Reject.Gauss.Proof.Local
/-! # One copy of the calls' coins for each party -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

/-- Give each party a copy of all tapes, and let each call read the copy of its owner. The tapes so read are again
independent. -/
theorem map_lift {ι : Type} [Fintype ι] (μ : C → Measure Γ) [∀ c, IsProbabilityMeasure (μ c)] (own : C → ι) :
    (Measure.pi fun _ : ι => Measure.infinitePi μ).map (fun γs c => γs (own c) c) = Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : (fun (γs : ι → C → Γ) c => γs (own c) c) ⁻¹' Set.pi s t =
      Set.univ.pi fun a => Set.pi (s.filter (own · = a)) t := by
    ext γs
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_univ, true_imp_iff, mem_filter]
    exact ⟨fun h a c hc => hc.2 ▸ h c hc.1, fun h c hc => h _ c ⟨hc, rfl⟩⟩
  rw [this, Measure.pi_pi]
  simp_rw [Measure.infinitePi_pi μ fun i _ => ht i]
  exact prod_fiberwise s own fun c => μ c (t c)

/-- An event on the tapes that is a product of events on the owners' copies has the product of their chances. -/
theorem measure_sides {ι : Type} [Fintype ι] (μ : C → Measure Γ) [∀ c, IsProbabilityMeasure (μ c)] (own : C → ι)
    (I : Finset ι) {B : Set (C → Γ)} (hB : MeasurableSet B) {A : ι → Set (C → Γ)}
    (h : ∀ γs : ι → C → Γ, (fun c => γs (own c) c) ∈ B ↔ ∀ a ∈ I, γs a ∈ A a) :
    Measure.infinitePi μ B = ∏ a ∈ I, Measure.infinitePi μ (A a) := by
  classical
  rw [← map_lift μ own, Measure.map_apply (by fun_prop) hB]
  have : (fun (γs : ι → C → Γ) c => γs (own c) c) ⁻¹' B = Set.univ.pi fun a => if a ∈ I then A a else Set.univ := by
    ext γs
    simp only [Set.mem_preimage, h, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine ⟨fun h a => ?_, fun h a ha => by simpa only [if_pos ha] using h a⟩
    split_ifs with ha
    exacts [h a ha, trivial]
  rw [this, Measure.pi_pi, ← prod_subset (subset_univ I) fun a _ ha => by rw [if_neg ha, measure_univ]]
  rw [map_lift μ own]
  exact prod_congr rfl fun a ha => by rw [if_pos ha]

end LowerBounds.Reject.Talk
