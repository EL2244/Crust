import LowerBounds.Reject.Talk.Calls.Proof.Paste
import LowerBounds.Reject.Talk.Calls.Proof.Tapes
/-! # The chance of a view is a product -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

namespace Calls
variable {P : Calls T R n J D Ω Msg C Γ}

theorem prob_tapes (h : P.Ok) : IsProbabilityMeasure P.tapes := by
  have := h.2.1
  unfold tapes; infer_instance

theorem measurable_chance [Countable Msg] [Countable C] (h : P.Ok) (j : Fin T) (v : Log T Msg) (k : Fin J) :
    Measurable fun p : D × (Fin T → Hold R n Ω) × State R n => P.chance j p.1 p.2.1 v k p.2.2 := by
  have := prob_tapes h
  have := h.1.2.1 j
  have hf : Measurable fun q : (D × (Fin T → Hold R n Ω) × State R n) × Ω × (C → Γ) =>
      (q.1.1, update q.1.2.1 j (q.1.2.2, q.2.1), q.2.2) :=
    measurable_fst.fst.prodMk ((measurable_update'.comp (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd.fst))).prodMk measurable_snd.snd)
  exact measurable_measure_prodMk_left (ν := (P.coins j).prod P.tapes) ((measurableSet_shows h {j}ᶜ v k).preimage hf)

theorem measurable_tapes [Countable Msg] [Countable C] (h : P.Ok) (d : D) (S : Finset (Fin T)) (v : Log T Msg)
    (k : Fin J) : Measurable fun x => P.tapes {γ | P.Shows d S v k x γ} := by
  have := prob_tapes h
  exact measurable_measure_prodMk_left (ν := P.tapes)
    ((measurableSet_shows h S v k).preimage (measurable_prodMk_left (x := d)))

/-- With the holdings outside `I` fixed, the chance of a view outside `I` is a product over `I`. -/
theorem factor [Countable Msg] [Countable C] (h : P.Ok) {d : D} {I : Finset (Fin T)} (hI : I.Nonempty) {w : Log T Msg}
    (hA : P.Apart d w I) (k : Fin J) (x₀ : Fin T → Hold R n Ω) :
    ∃ r : Fin T → Hold R n Ω → ℝ≥0∞, (∀ i, Measurable (r i)) ∧ (∀ i y, r i y ≤ 1) ∧
      ∀ x, P.tapes {γ | P.Shows d Iᶜ w k (I.piecewise x x₀) γ} = ∏ i ∈ I, r i (x i) := by
  classical
  have := h.2.1
  have := prob_tapes h
  obtain ⟨a₀, ha₀⟩ := id hI
  let own : C → Fin T := fun c => if hc : ∃ i ∈ I, P.Takes d w c i then hc.choose else a₀
  have ho : ∀ c, own c ∈ I := fun c => by
    simp only [own]; split_ifs with hc
    exacts [hc.choose_spec.1, ha₀]
  have hown : ∀ c, ∀ i ∈ I, P.Takes d w c i → own c = i := fun c i hi ht => by
    have hc : ∃ i ∈ I, P.Takes d w c i := ⟨i, hi, ht⟩
    simp only [own, dif_pos hc]
    exact hA c _ hc.choose_spec.1 i hi hc.choose_spec.2 ht
  have hm := measurableSet_shows h Iᶜ w k
  by_cases hex : ∃ x g, P.Shows d Iᶜ w k (I.piecewise x x₀) g
  swap
  · refine ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => zero_le_one, fun x => ?_⟩
    rw [prod_eq_zero ha₀ rfl, show {γ | P.Shows d Iᶜ w k (I.piecewise x x₀) γ} = ∅ from
      Set.eq_empty_of_forall_notMem fun g hg => hex ⟨x, g, hg⟩, measure_empty]
  obtain ⟨y', g, hy⟩ := hex
  have hyo : ∀ z : Fin T → Hold R n Ω, ∀ b ∉ I, I.piecewise z x₀ b = x₀ b := fun z b hb =>
    piecewise_eq_of_notMem _ _ _ hb
  have hyi : ∀ z : Fin T → Hold R n Ω, ∀ b ∈ I, I.piecewise z x₀ b = z b := fun z b hb =>
    piecewise_eq_of_mem _ _ _ hb
  have hy0 := hyo y'
  generalize I.piecewise y' x₀ = y at hy hy0
  let A : Fin T → Set (Hold R n Ω × (C → Γ)) := fun a =>
    {p | P.Shows d Iᶜ w k (update y a p.1) fun c => if own c = a then p.2 c else g c}
  have hAm : ∀ a, MeasurableSet (A a) := fun a => by
    have hf : Measurable fun p : Hold R n Ω × (C → Γ) =>
        (d, update y a p.1, fun c => if own c = a then p.2 c else g c) :=
      measurable_const.prodMk (((measurable_update y).comp measurable_fst).prodMk
        (Measurable.of_eval fun c => by split_ifs <;> fun_prop))
    exact hm.preimage hf
  refine ⟨fun a s => P.tapes (Prod.mk s ⁻¹' A a), fun a => measurable_measure_prodMk_left (hAm a),
    fun _ _ => prob_le_one, fun x => ?_⟩
  have hf : Measurable fun γ : C → Γ => (d, I.piecewise x x₀, γ) := by fun_prop
  refine measure_sides P.tape own I (hm.preimage hf) (A := fun a => Prod.mk (x a) ⁻¹' A a)
    fun γs => ⟨fun hs a ha => ?_, fun hs => ?_⟩
  · have := paste hI ho hown (xs := fun b => if b = a then I.piecewise x x₀ else y)
      (γs := fun b => if b = a then fun c => γs (own c) c else g) (x := update y a (x a)) (k := k)
      (fun b hb => ?_) (fun b _ b' hb' => ?_) fun b _ => ?_
    · change P.Shows d Iᶜ w k (update y a (x a)) fun c => if own c = a then γs a c else g c
      convert this using 2 with c
      split_ifs with e
      exacts [by simp only [e], rfl]
    · by_cases e : b = a
      · subst e; simp only [update_self, if_true, hyi x b hb]
      · simp only [update_of_ne e, if_neg e]
    · have e : b' ≠ a := fun e => hb' (e ▸ ha)
      rw [update_of_ne e]
      split_ifs
      exacts [(hyo x b' hb').trans (hy0 b' hb').symm, rfl]
    · by_cases e : b = a
      · simp only [if_pos e]; exact hs
      · simp only [if_neg e]; exact hy
  · have := paste hI ho hown (xs := fun a => update y a (x a))
      (γs := fun a c => if own c = a then γs a c else g c) (x := I.piecewise x x₀) (k := k)
      (fun b hb => by rw [update_self, hyi x b hb]) (fun b hb b' hb' => ?_) hs
    · simp only [if_true] at this
      exact this
    · have e : b' ≠ b := fun e => hb' (e ▸ hb)
      rw [update_of_ne e, hy0 b' hb', hyo x b' hb']

end Calls
end LowerBounds.Reject.Talk
