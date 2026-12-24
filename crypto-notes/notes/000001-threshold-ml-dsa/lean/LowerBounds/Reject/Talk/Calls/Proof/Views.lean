import LowerBounds.Reject.Talk.Calls.Proof.Factor
/-! # Views partition the passing runs -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem sum_lintegral_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι) (f : ι → X → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

theorem tsum_lintegral_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (f : ι → X → ℝ≥0∞) :
    ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (sum_lintegral_le μ s f).trans (lintegral_mono fun x => ENNReal.sum_le_tsum s)

namespace Calls
variable {P : Calls T R n J D Ω Msg C Γ}

theorem apart_see (S : Finset (Fin T)) (d : D) (l : Log T Msg) : P.Apart d (see S l) = P.Apart d l :=
  funext fun I => by simp only [Apart, takes_see]

theorem Shows.unique {d : D} {S : Finset (Fin T)} {v v' : Log T Msg} {k : Fin J} {x : Fin T → Hold R n Ω} {γ : C → Γ}
    (h : P.Shows d S v k x γ) (h' : P.Shows d S v' k x γ) : v = v' := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  rw [(hl.unique hl').1]

theorem measurableSet_shows_at [Countable Msg] [Countable C] (h : P.Ok) (d : D) (S : Finset (Fin T)) (v : Log T Msg)
    (k : Fin J) (x : Fin T → Hold R n Ω) : MeasurableSet {γ | P.Shows d S v k x γ} := by
  have hf : Measurable fun γ : C → Γ => (d, x, γ) := by fun_prop
  exact (measurableSet_shows h S v k).preimage hf

theorem tsum_tapes_le [Countable Msg] [Countable C] (h : P.Ok) (d : D) (S : Finset (Fin T)) (k : Fin J)
    (x : Fin T → Hold R n Ω) : ∑' v, P.tapes {γ | P.Shows d S v k x γ} ≤ 1 := by
  have := prob_tapes h
  refine (tsum_measure_le_measure_univ (fun v => (measurableSet_shows_at h d S v k x).nullMeasurableSet)
    fun v v' hv => Disjoint.aedisjoint (Set.disjoint_left.2 fun γ h1 h2 => hv (Shows.unique h1 h2))).trans_eq
    measure_univ

/-- The chance of a coarse view is the sum of the chances of the finer views above it. -/
theorem tapes_eq_tsum [Countable Msg] [Countable C] [DecidableEq (Log T Msg)] (h : P.Ok) (d : D)
    {S S' : Finset (Fin T)} (hS : S ⊆ S') (w : Log T Msg) (k : Fin J) (x : Fin T → Hold R n Ω) :
    P.tapes {γ | P.Shows d S w k x γ} = ∑' v, if see S v = w then P.tapes {γ | P.Shows d S' v k x γ} else 0 := by
  have e : {γ | P.Shows d S w k x γ} = ⋃ v, if see S v = w then {γ | P.Shows d S' v k x γ} else ∅ := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_ite_empty_right]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨see S' l, see_see hS l, l, hl, rfl⟩
    · rintro ⟨v, rfl, l, hl, rfl⟩
      exact ⟨l, hl, (see_see hS l).symm⟩
  rw [e, measure_iUnion]
  · refine tsum_congr fun v => ?_
    split_ifs
    exacts [rfl, measure_empty]
  · refine fun v v' hv => Set.disjoint_left.2 fun γ h1 h2 => hv ?_
    rw [Set.mem_ite_empty_right] at h1 h2
    exact Shows.unique h1.2 h2.2
  · intro v
    split_ifs
    exacts [measurableSet_shows_at h d S' v k x, MeasurableSet.empty]

theorem chance_eq [Countable Msg] [Countable C] (h : P.Ok) (j : Fin T) (d : D) (x : Fin T → Hold R n Ω)
    (v : Log T Msg) (k : Fin J) (s : State R n) :
    ∫⁻ ω, P.tapes {γ | P.Shows d {j}ᶜ v k (update x j (s, ω)) γ} ∂P.coins j = P.chance j d x v k s := by
  have := prob_tapes h
  have hf : Measurable fun q : Ω × (C → Γ) => (d, update x j (s, q.1), q.2) :=
    measurable_const.prodMk (((measurable_update x).comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)
  exact (Measure.prod_apply ((measurableSet_shows h {j}ᶜ v k).preimage hf)).symm

end Calls
end LowerBounds.Reject.Talk
