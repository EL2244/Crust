import Ml87.Glaze.Moulin.Proof.Engine.RunInvStep
-- A copy of `Moulin.Proof.Engine.RunInvGrow`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F}

structure Run.Later (a b : Run G) : Prop where
  (seat : b.party = a.party) (task : b.dg.1 = a.dg.1) (x : b.x = a.x) (first : b.first = a.first) (dg : a.dg.2 <:+ b.dg.2)
  (rest : a.dg.2 ≠ [] → b.rest = a.rest) (done : a.wait = none → b = a)
structure World.Grows (w w' : World G) : Prop where
  (runs : ∀ (c : ℕ) (a : Run G), w.runs[c]? = some a → ∃ b, w'.runs[c]? = some b ∧ a.Later b)
  (tags : w.tags <:+ w'.tags) (fours : w.fours <:+ w'.fours) (passed : w.passed <:+ w'.passed)
theorem after_spec (μ : Mode F) (w : World G) (c : ℕ) (a : Run G) (y) : ∃ (b : Run G) (τ : List (Tag G)),
    (w.after μ c a y).2 = { w with runs := w.runs.set c b, tags := τ ++ w.tags } ∧ b.party = a.party ∧ b.dg = a.dg ∧
    b.x = a.x ∧ b.rest = a.rest ∧ b.given = a.given ∧ (a.dg.2 ≠ [] → b.first = a.first) ∧
    (a.kept = none → b.kept.isSome → b.wait = none) ∧ ∀ t ∈ τ, t.party = a.party ∧ t.dg = a.dg := by
  obtain (_ | kept) | ⟨m, k⟩ := y
  · exact ⟨_, [], rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, by simp⟩
  · by_cases h : μ.stops a kept
    · exact ⟨{ a with wait := none }, [], by simp only [World.after, if_pos h], rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        fun _ _ => rfl, by simp⟩
    · exact ⟨{ a with wait := none, kept := kept }, [⟨a.party, .final, a.dg, 0, none⟩], by simp only [World.after, if_neg h],
        rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, by simp⟩
  · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun h => if_neg h, fun h h' => by simp [h] at h', fun t ht => ?_⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht; exact ⟨rfl, rfl⟩
theorem Run.Later.refl (a : Run G) : a.Later a := ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, fun _ => rfl, fun _ => rfl⟩
theorem World.Grows.refl (w : World G) : w.Grows w :=
  ⟨fun _ a h => ⟨a, h, .refl a⟩, List.suffix_refl _, List.suffix_refl _, List.suffix_refl _⟩
theorem World.Fourth.frame {w w' : World G} {d g} (h : w.Fourth d g w') :
    w'.runs = w.runs ∧ w'.tags = w.tags ∧ w'.passed = w.passed ∧ w.fours <:+ w'.fours := by
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := h
  · exact ⟨rfl, rfl, rfl, List.suffix_refl _⟩
  · exact ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩
theorem fourth_if {w w' : World G} {p : Prop} [Decidable p] {d g} (h : if p then w.Fourth d g w' else g = 0 ∧ w' = w) :
    w'.runs = w.runs ∧ w'.tags = w.tags ∧ w'.passed = w.passed ∧ w.fours <:+ w'.fours := by
  split_ifs at h
  · exact h.frame
  · rw [h.2]; exact ⟨rfl, rfl, rfl, List.suffix_refl _⟩
theorem later_set {l : List (Run G)} {c : ℕ} {a b : Run G} (ha : l[c]? = some a) (hb : a.Later b) (c' : ℕ) (a' : Run G)
    (h : l[c']? = some a') : ∃ b', (l.set c b)[c']? = some b' ∧ a'.Later b' := by
  by_cases hc : c = c'
  · subst hc
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans h)
    exact ⟨b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, hb⟩
  · exact ⟨a', by rw [List.getElem?_set_ne hc, h], .refl _⟩
theorem later_drop (a : Run G) : a.Later { a with wait := none } :=
  ⟨rfl, rfl, rfl, rfl, List.suffix_refl _, fun _ => rfl, fun h => by rw [← h]⟩
theorem Moves.grows {x : Move F} {w w'} (h : Moves ρ s μ x w w') : w.Grows w' := by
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
theorem Moves.length {x : Move F} {w w'} (h : Moves ρ s μ x w w') : w.runs.length ≤ w'.runs.length := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨b, hb, -⟩ := h.grows.runs c _ (List.getElem?_eq_getElem hc)
  exact (List.getElem?_eq_some_iff.1 hb).1
def Move.Touches (c : ℕ) : Move F → Prop | .reply c' .. | .audit c' => c' = c | _ => False
theorem Moves.other {x : Move F} {w w'} {c : ℕ} {a : Run G} (h : Moves ρ s μ x w w') (hx : ¬ x.Touches c) (ha : w.runs[c]? = some a) :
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
theorem Moves.new {x : Move F} {w w'} {c : ℕ} {a : Run G} (h : Moves ρ s μ x w w') (hc : w.runs.length ≤ c) (ha : w'.runs[c]? = some a) :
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
