import MoulinHelped.Proof.Selection.SmallCount
import MoulinHelped.Proof.Selection.SmallPick
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem marked_after {p p' : Selector G} {l sil ex : List (Party G)} (hN : p'.blamed = p.blamed ++ l)
    (hQ : p'.queue = p.queue ++ sil) (hX : p'.suspects = p.suspects ++ ex) :
    p'.marked = p.marked ∪ (l ++ sil ++ ex).toFinset := by
  ext i; simp only [Selector.marked, hN, hQ, hX, List.mem_toFinset, List.mem_append, mem_union]; tauto

theorem count_after {p p' : Selector G} {S : Finset (Party G)} {l sil ex : List (Party G)} {r : List (Finset (Party G))}
    (hN : p'.blamed = p.blamed ++ l) (hQ : p'.queue = p.queue ++ sil) (hX : p'.suspects = p.suspects ++ ex)
    (hP : p'.disputes = p.disputes ++ r) (hadd : ∀ i ∈ l ++ sil ++ ex, i ∈ S) (hr : ∀ e ∈ r, e ⊆ S)
    (hSm : Disjoint S p.marked) (hSA : Disjoint S ((apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅)) :
    p.count ≤ p'.count ∧ ((l ++ sil ++ ex ≠ [] ∨ ∃ e ∈ r, Disjoint e p.marked) → p.count < p'.count) := by
  have hm := marked_after hN hQ hX
  set D := (l ++ sil ++ ex).toFinset
  have hDS : D ⊆ S := fun i hi => hadd i (List.mem_toFinset.1 hi)
  have hDm : Disjoint D p.marked := disjoint_of_subset_left hDS hSm
  obtain ⟨g1, g2⟩ := count_grow (P := p.disputes) (Nw := r) (M := p.marked) hSA hDS hr
  have hc : #(p.marked ∪ D) = #p.marked + #D := card_union_of_disjoint hDm.symm
  unfold Selector.count
  rw [hm, hP, hc]
  refine ⟨by omega, fun h => ?_⟩
  rcases h with h | ⟨e, he, hde⟩
  · have : 0 < #D := card_pos.2 (by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨i, List.mem_toFinset.2 hi⟩)
    omega
  · by_cases hD : D = ∅
    · have := g2 ⟨e, he, by rw [hD, union_empty]; exact hde⟩
      omega
    · have : 0 < #D := card_pos.2 (nonempty_iff_ne_empty.2 hD)
      omega

variable (ρ) in
def noteNamed (p1 : Selector G) (y : Finding G) : List (Party G) :=
  p1.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (y.disputes.foldl (fun l e =>
    if e ∈ l then l else l ++ [e]) p1.disputes).countP (i ∈ ·)).toFinset \ p1.blamed.toFinset).sort (· ≤ ·)
variable (ρ) in
def noteJ (p1 : Selector G) (S : List (Party G)) (y : Finding G) : List (Party G) × Option (Party G → MoulinMajority.Twin) :=
  y.misfit.elim (noteNamed ρ p1 y, none) fun x => blameByDecoding ρ p1 S x (S.length + 1) (noteNamed ρ p1 y)

theorem note_shape (p1 : Selector G) (S : List (Party G)) (y : Finding G) (hw : p1.wide = false)
    (hdec : ∀ v, (noteJ ρ p1 S y).2 = some v → (decode ρ v S).isSome) :
    ∃ ex, (Selector.note ρ p1 S y).queue = p1.queue.filter (· ∉ y.silent) ++ y.silent ∧
      (Selector.note ρ p1 S y).suspects = p1.suspects ++ ex ∧ (Selector.note ρ p1 S y).wide = false ∧
      (ex = [] ∨ ∃ v c, (noteJ ρ p1 S y).2 = some v ∧ decode ρ v S = some c ∧ ex = off ρ v c S) ∧
      ∀ v, (noteJ ρ p1 S y).2 = some v → ¬ p1.blamed.length < (noteJ ρ p1 S y).1.length →
        ∃ c, decode ρ v S = some c ∧ ex = off ρ v c S := by
  unfold Selector.note
  dsimp only
  split
  · rename_i hnone
    refine ⟨[], rfl, by simp, hw, Or.inl rfl, fun v hv _ => ?_⟩
    exfalso; have : (noteJ ρ p1 S y).2 = none := hnone
    rw [hv] at this; simp at this
  · rename_i v hnv
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hg
    · exact ⟨[], rfl, by simp, rfl, Or.inl rfl, fun v' _ hng => absurd hg hng⟩
    · split
      · rename_i c hc
        refine ⟨off ρ v c S, rfl, rfl, rfl, Or.inr ⟨v, c, hnv, hc, rfl⟩, fun v' hv' _ => ?_⟩
        have : v' = v := by
          have h' : (noteJ ρ p1 S y).2 = some v := hnv
          rw [hv'] at h'; exact Option.some.inj h'
        subst this; exact ⟨c, hc, rfl⟩
      · rename_i hc
        exfalso
        have := hdec v hnv
        rw [hc] at this; simp at this
end MoulinHelped
