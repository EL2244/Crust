import Moulin.Proof.Engine.RunInvGrow
import MoulinUnaided.Carries.Proof.Engine.RunInvStep
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F}

theorem MovesC.grows {x : Move F} {w w'} (h : MovesC ρ s μ x w w') : w.Grows w' := by
  cases h with
  | stay => exact .refl _
  | @start _ j t x y =>
    obtain ⟨b, τ, e, -⟩ := after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [e]
    refine ⟨fun c a h => ⟨a, ?_, .refl a⟩, List.suffix_append _ _, List.suffix_refl _, List.suffix_refl _⟩
    have hc := (List.getElem?_eq_some_iff.1 h).1
    simp only [World.push]
    rw [List.getElem?_set_ne hc.ne', List.getElem?_append_left hc, h]
  | @reply _ c a e k r held off g v y ha hw _ h4 =>
    obtain ⟨h1, h2, h3, h5⟩ := fourth_if h4
    obtain ⟨b, τ, e', hs, hd, hx, hr, -, hf, -⟩ := after_spec μ v c (v.heard μ a e r off) y
    rw [e']
    refine ⟨fun c' a' h => ?_, by simp only [h2]; exact List.suffix_append _ _, h5, by simp only [h3]; exact List.suffix_refl _⟩
    simp only [h1]
    exact later_set ha ⟨hs, by rw [hd]; rfl, hx, hf (List.cons_ne_nil _ _), by rw [hd]; exact List.suffix_cons _ _,
      fun hn => hr.trans (if_neg hn), fun hn => by simp [hw] at hn⟩ c' a' h
  | refuse ha | audit ha => exact ⟨later_set ha (later_drop _), List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩
  | four _ _ _ h4 =>
    obtain ⟨h1, h2, h3, h5⟩ := h4.frame
    exact ⟨fun c a h => ⟨a, h1 ▸ h, .refl a⟩, h2 ▸ List.suffix_refl _, h5, h3 ▸ List.suffix_refl _⟩
  | pass => exact ⟨fun c a h => ⟨a, h, .refl a⟩, List.suffix_refl _, List.suffix_refl _, List.suffix_cons _ _⟩
theorem MovesC.length {x : Move F} {w w'} (h : MovesC ρ s μ x w w') : w.runs.length ≤ w'.runs.length := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨b, hb, -⟩ := h.grows.runs c _ (List.getElem?_eq_getElem hc)
  exact (List.getElem?_eq_some_iff.1 hb).1
theorem MovesC.other {x : Move F} {w w'} {c : ℕ} {a : Run G} (h : MovesC ρ s μ x w w') (hx : ¬ x.Touches c) (ha : w.runs[c]? = some a) :
    w'.runs[c]? = some a := by
  have hc := (List.getElem?_eq_some_iff.1 ha).1
  cases h with
  | stay | pass => exact ha
  | @start _ j t x y =>
    obtain ⟨b, τ, e, -⟩ := after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [e]; simp only [World.push]
    rw [List.getElem?_set_ne hc.ne', List.getElem?_append_left hc, ha]
  | @reply _ c' a' e k r held off g v y _ _ _ h4 =>
    obtain ⟨b, τ, e', -⟩ := after_spec μ v c' (v.heard μ a' e r off) y
    rw [e']; simp only [(fourth_if h4).1]
    rw [List.getElem?_set_ne hx, ha]
  | refuse | audit => exact (List.getElem?_set_ne hx).trans ha
  | four _ _ _ h4 => rw [h4.frame.1, ha]
theorem MovesC.new {x : Move F} {w w'} {c : ℕ} {a : Run G} (h : MovesC ρ s μ x w w') (hc : w.runs.length ≤ c) (ha : w'.runs[c]? = some a) :
    c = w.runs.length ∧ x = .start a.party a.dg.1 ∧ w.Starts ρ a.party a.dg.1 := by
  have hl := (List.getElem?_eq_some_iff.1 ha).1
  cases h with
  | stay | pass => exact absurd hl (not_lt.2 hc)
  | @start _ j t x y hs =>
    obtain ⟨b, τ, e, h1, h2, -⟩ := after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    rw [e] at ha hl
    simp only [World.push, List.length_set, List.length_append, List.length_singleton] at ha hl
    obtain rfl : c = w.runs.length := by omega
    rw [List.getElem?_set_self (by simp)] at ha
    obtain rfl := Option.some.inj ha
    rw [h1, h2]; exact ⟨rfl, rfl, hs⟩
  | @reply _ c' a' e k r held off g v y _ _ _ h4 =>
    obtain ⟨b, τ, e', -⟩ := after_spec μ v c' (v.heard μ a' e r off) y
    rw [e'] at hl; simp only [(fourth_if h4).1, List.length_set] at hl; omega
  | refuse | audit => simp only [World.drop, List.length_set] at hl; omega
  | four _ _ _ h4 => rw [h4.frame.1] at hl; omega
end Moulin.Engine
