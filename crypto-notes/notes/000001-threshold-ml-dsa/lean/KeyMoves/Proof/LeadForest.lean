import KeyMoves.Proof.LeadCast

/-! # The keys of nodes in a replay -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {y : Layout} {L W : Finset ℕ} {j g g' : ℕ} {r r' : Run T} {came came' : Finset ℕ → Key T}

theorem Layout.not_added (hj : j ∈ L) (out : j ∉ W) (h : ¬ y.Adds L j W) :
    (y.parent W = none ∧ j ∈ y.makers L W) ∨ ∃ W', y.parent W = some W' ∧ j ∉ W' := by
  by_contra n
  simp only [not_or, not_and, not_exists, not_not] at n
  exact h ⟨hj, out, n.1, n.2⟩
theorem Layout.Wood.other (h : y.Wood L) (hW : W ∈ y.nodes) (e : y.parent W = none) (hj : j ∈ y.makers L W) :
    ((y.makers L W).erase j).headD 0 ∈ L.erase j ∧ ∀ l ∈ y.makers L W, l ≠ j → ((y.makers L W).erase j).headD 0 = l := by
  obtain ⟨a, b, m, ne, ha, hb⟩ := h.two W hW e
  rw [m] at hj ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  rcases hj with rfl | rfl
  · simp [ne.symm, (mem_sdiff.1 hb).1]
  · simp [ne, (mem_sdiff.1 ha).1]
/-- The keys of the nodes that a place holds depend on its run keys toward the members and on the keys that came. -/
theorem Run.nk_same (h : y.Wood L) (hj : j ∈ L) (s : r.sets.1 = L) (s' : r'.sets.1 = L) (m : r.me.index = j) (m' : r'.me.index = j) (rid : r.rid = r'.rid)
    (key : ∀ l ∈ L.erase j, r.key D ⟨false, l⟩ = r'.key D ⟨false, l⟩) (same : ∀ W ∈ y.nodes, y.Adds L j W → came W = came' W) :
    ∀ W ∈ y.nodes, j ∉ W → r.nk D y came W = r'.nk D y came' W := by
  refine h.down fun W hW ih out => ?_
  by_cases a : y.Adds L j W
  · rw [nk_added (by rwa [s, m]), nk_added (by rwa [s', m']), same W hW a]
  have b : ¬ y.Adds r.sets.1 r.me.index W := by rwa [s, m]
  have b' : ¬ y.Adds r'.sets.1 r'.me.index W := by rwa [s', m']
  rcases Layout.not_added hj out a with ⟨e, mk⟩ | ⟨W', e, out'⟩
  · simp only [nk_top b e, nk_top b' e, Run.kappa, s, s', m, m', rid, key _ (h.other hW e mk).1]
  · rw [nk_down h hW b e, nk_down h hW b' e, ih W' e out', rid]

section
variable {ρ : ℕ → Run T} (h : y.Wood L) (sets : ∀ j, (ρ j).sets.1 = L) (me : ∀ j, (ρ j).me.index = j) (rid : ∀ i j, (ρ i).rid = (ρ j).rid)
  (key : ∀ i j, i ≠ j → (ρ i).key D ⟨false, j⟩ = (ρ j).key D ⟨false, i⟩)
include h sets me rid key
/-- Both makers of a top form the same keys below it. -/
theorem makers_agree : ∀ W ∈ y.nodes, ∀ g ∈ y.makers L (y.top W), ∀ g' ∈ y.makers L (y.top W),
    (ρ g).nk D y (fun _ => .own 0) W = (ρ g').nk D y (fun _ => .own 0) W := by
  refine h.down fun W hW ih g hg g' hg' => ?_
  have b {g} (hg : g ∈ y.makers L (y.top W)) : ¬ y.Adds (ρ g).sets.1 (ρ g).me.index W := by rw [sets, me]; exact h.maker_not_added hW hg
  rcases e : y.parent W with _ | W'
  · by_cases c : g = g'
    · rw [c]
    rw [Layout.top_self e] at hg hg'
    have hg₁ := Layout.top_self e ▸ hg
    rw [Run.nk_top (b ((Layout.top_self e).symm ▸ hg)) e, Run.nk_top (b ((Layout.top_self e).symm ▸ hg')) e, sets, sets, me, me,
      (h.other hW e hg).2 g' hg' (Ne.symm c), (h.other hW e hg').2 g hg c]
    simp only [Run.kappa, me, key g g' c, rid g g', min_comm g, max_comm g]
  · rw [Run.nk_down h hW (b hg) e, Run.nk_down h hW (b hg') e, ih W' e g (h.top_up hW e ▸ hg) g' (h.top_up hW e ▸ hg'), rid g g']
/-- With true parts each member holds the keys that the makers form. -/
theorem true_parts (hj : j ∈ L) (parts : ∀ W ∈ y.nodes, y.Adds L j W → ∀ g, y.giver L W j = some g → came W = (ρ g).nk D y (fun _ => .own 0) W) :
    ∀ W ∈ y.nodes, j ∉ W → ∀ g ∈ y.makers L (y.top W), (ρ j).nk D y came W = (ρ g).nk D y (fun _ => .own 0) W := by
  refine h.down fun W hW ih out g hg => ?_
  by_cases a : y.Adds L j W
  · obtain ⟨g', e⟩ := h.giver hW j
    rw [Run.nk_added (by rwa [sets, me]), parts W hW a g' e, makers_agree h sets me rid key W hW g' (Layout.giver_maker e) g hg]
  have b : ¬ y.Adds (ρ j).sets.1 (ρ j).me.index W := by rwa [sets, me]
  rcases Layout.not_added hj out a with ⟨e, mk⟩ | ⟨W', e, out'⟩
  · rw [← makers_agree h sets me rid key W hW j ((Layout.top_self e).symm ▸ mk) g hg, Run.nk_top b e, Run.nk_top b e]
  · rw [Run.nk_down h hW b e, Run.nk_down h hW (by rw [sets, me]; exact h.maker_not_added hW hg) e, ih W' e out' g (h.top_up hW e ▸ hg), rid j g]
end
/-- A place gives no part to itself. -/
theorem Layout.Wood.part_ne (h : y.Wood L) (e : y.part L g j ≠ []) : g ≠ j ∧ g ∈ L ∧ ∀ W ∈ y.part L g j, W ∈ y.nodes ∧ g ∉ W := by
  have all (W) (hW : W ∈ y.part L g j) : g ≠ j ∧ g ∈ L ∧ W ∈ y.nodes ∧ g ∉ W := by
    obtain ⟨a, b, c⟩ := Layout.mem_part.1 hW
    have m := mem_sdiff.1 (h.maker a (Layout.giver_maker c))
    exact ⟨by rintro rfl; exact h.maker_not_added a (Layout.giver_maker c) b, m.1, a, fun o => m.2 (h.top_subset a o)⟩
  obtain ⟨W, hW⟩ := List.exists_mem_of_ne_nil _ e
  exact ⟨(all W hW).1, (all W hW).2.1, fun W hW => (all W hW).2.2⟩

end KeyMoves
