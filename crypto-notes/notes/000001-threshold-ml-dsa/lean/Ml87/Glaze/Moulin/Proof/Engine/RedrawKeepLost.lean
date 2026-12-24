import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
-- A copy of `Moulin.Proof.Engine.RedrawKeepLost`, cut to what is used here, with no constant changed.
open Shared.Circuit
noncomputable section
namespace Moulin.Engine.Redraw.Keep
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {i : ℕ} {u u' : Secrets}

variable {β : Type} {w w' : World G} {μ : Mode F} {x : Move F}
theorem next_leaf_inl {p : PartyProg G β} {a : β} (h : Next p (.inl a)) : Leaf p a := by
  generalize e : (Sum.inl a : Halt G β) = y at h
  induction h with
  | ret b => cases e; exact .ret _
  | coin i _ ih => exact .coin i (ih e)
  | draw z _ ih => exact .ask z (ih e)
  | fly => cases e
theorem next_leaf_inr {p : PartyProg G β} {m : Sent G} {k : Got G → PartyProg G β} (h : Next p (.inr (m, k))) {r : Got G} {o : β}
    (ho : Leaf (k r) o) : Leaf p o := by
  generalize e : (Sum.inr (m, k) : Halt G β) = y at h
  induction h with
  | ret b => cases e
  | coin i _ ih => exact .coin i (ih e)
  | draw z _ ih => exact .ask z (ih e)
  | fly m' k' => cases e; exact .ask r ho
theorem getLast?_cons_of_ne {γ : Type} {l : List γ} (hl : l ≠ []) (r : γ) : (r :: l).getLast? = l.getLast? := by
  obtain ⟨z, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [List.getLast?_cons_cons]
theorem moved_heard {c : ℕ} {a b : Run G} (h : Moved i c a) (hs : b.party = a.party) (ht : b.dg.1 = a.dg.1)
    (hd : ∃ r, b.dg.2 = r :: a.dg.2) : Moved i c b := by
  obtain ⟨r, e⟩ := hd
  rcases h with ⟨hc, hl⟩ | ⟨⟨r', hr', hu⟩, h2⟩
  · exact .inl ⟨hc, by unfold Run.Leads at hl ⊢; rw [ht, hs]; exact hl⟩
  · refine .inr ⟨⟨r', ?_, by rw [ht]; exact hu⟩, by rw [e, List.length_cons]; omega⟩
    rw [e, getLast?_cons_of_ne (List.ne_nil_of_length_pos (by omega))]; exact hr'
variable (ρ i u u') in
def Gone (c : ℕ) (a : Run G) : Prop := Moved i c a ∧ Fails ρ u u' a.dg.1 a.party a.kept ∧
  ∀ y ∈ a.wait, ∀ r o, Leaf (y.2 r).run o → Fails ρ u u' a.dg.1 a.party o
theorem lost_iff : Lost ρ i u u' w ↔ ∃ c a, w.runs[c]? = some a ∧ Gone ρ i u u' c a := by
  simp only [Lost, Gone]
theorem gone_drop {c : ℕ} {a : Run G} (h : Gone ρ i u u' c a) : Gone ρ i u u' c { a with wait := none } :=
  ⟨h.1, h.2.1, fun _ hy => nomatch hy⟩
theorem gone_after {c : ℕ} {a : Run G} {e k} (h : Gone ρ i u u' c a) (hw : a.wait = some (e, k)) (w₀ : World G)
    (r : Common G) (off : Dealt) {got y} (hy : Next (k got).run y) (hc : c < w.runs.length) :
    ∃ b, (w.after μ c (w₀.heard μ a e r off) y).2.runs[c]? = some b ∧ Gone ρ i u u' c b := by
  have hM : Moved i c (w₀.heard μ a e r off) := moved_heard h.1 rfl rfl ⟨r, rfl⟩
  have hk := h.2.2 (e, k) (by rw [hw]; rfl) got
  unfold World.after
  rcases y with (_ | κ) | ⟨m, k'⟩
  · exact ⟨_, List.getElem?_set_self hc, hM, h.2.1, fun _ hy => nomatch hy⟩
  · dsimp only
    split_ifs
    · exact ⟨_, List.getElem?_set_self hc, hM, h.2.1, fun _ hy => nomatch hy⟩
    · exact ⟨_, List.getElem?_set_self hc, hM, fun κ' e' => by cases e'; exact hk _ (next_leaf_inl hy) κ rfl,
        fun _ hy => nomatch hy⟩
  · refine ⟨_, List.getElem?_set_self hc, hM, h.2.1, fun y hy r' o ho => ?_⟩
    cases hy
    exact hk o (next_leaf_inr hy ho)
theorem lost_moves (hm : Moves ρ s μ x w w') (hl : Lost ρ i u u' w) : Lost ρ i u u' w' := by
  rw [lost_iff] at hl ⊢
  obtain ⟨c, a, ha, h⟩ := hl
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  by_cases ht : x.Touches c
  swap
  · exact ⟨c, a, hm.other ht ha, h⟩
  cases hm with
  | stay => exact ⟨c, a, ha, h⟩
  | @reply _ c' a' e k r held off g w'' y ha' hw _ h4 hy =>
    cases ht
    cases ha.symm.trans ha'
    obtain ⟨e1, -, -, -⟩ := fourth_if h4
    obtain ⟨b, hb, hg⟩ := gone_after h hw w'' r off hy (w := w'') (by rw [e1]; exact lt)
    exact ⟨c, b, hb, hg⟩
  | @refuse _ c' a' r held off ha' _ =>
    cases ht
    cases ha.symm.trans ha'
    exact ⟨c, _, List.getElem?_set_self lt, gone_drop h⟩
  | @audit _ c' a' ha' _ =>
    cases ht
    cases ha.symm.trans ha'
    exact ⟨c, _, List.getElem?_set_self lt, gone_drop h⟩
  | start => cases ht
  | four => cases ht
  | pass => cases ht
end Moulin.Engine.Redraw.Keep
