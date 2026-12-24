import Graupel.Resets.Witness.ReachSpec
/-! # Graupel under copies: the reach of the budget, proved -/
noncomputable section
namespace Graupel.Resets.Reach
open Classical Finset Function Common

theorem lone : Lone := fun _ w C t i s L one k b => by
  obtain ⟨g, hg, good⟩ := b t L ⟨by simp [one], fun j hj => by rw [one, mem_singleton] at hj; exact ⟨s, hj ▸ k⟩⟩
  rw [one, mem_singleton] at hg; exact hg ▸ good
theorem global : Global := fun _ F C w t L k f j bad => by
  have : ¬ w.Within C := fun h => let ⟨g, hg, good⟩ := h.1 t L j; bad g hg good
  simp [verdict, this]
theorem threshold : Threshold := fun _ w C H T few tasks sound t L ⟨⟨i, hi⟩, all⟩ => by
  obtain ⟨s, p, hp, e, _⟩ := all i hi
  have big : T ≤ #t.signers := by simpa [e] using tasks p hp
  obtain ⟨g, hg, out⟩ := not_subset.1 fun h : t.signers ⊆ C ∪ H => absurd (card_le_card h) (by omega)
  rw [mem_union, not_or] at out
  have m : g ∈ t.signers \ C := mem_sdiff.2 ⟨hg, out.1⟩
  obtain ⟨s', k⟩ := all g m
  exact ⟨g, m, s', k, sound _ out.2⟩
theorem restore : Restore := fun _ w p hp p' hp' h r r' S rid I I' m m' e ⟨y, hy⟩ apart a a' c => by
  have diff : I ≠ I' := fun q => disjoint_left.1 apart hy (q ▸ hy)
  have one {a b z : List (ℕ × Input)} (x : a <:+ z) (y : b <:+ z) (n : a.length = b.length) : a = b :=
    (List.suffix_of_suffix_length_le x y n.le).eq_of_length n
  rcases c p hp p' hp' rfl e with u | u
  · have := one (a.trans u) a' rfl; simp at this; exact diff this.2.1
  · have := one a (a'.trans u) rfl; simp at this; exact diff this.2.1
theorem free : Free := fun _ _ _ => ⟨fun same _ _ ⟨⟨i, hi⟩, all⟩ => let ⟨s, k⟩ := all i hi
    ⟨i, hi, s, k, fun p m p' m' e e' => .inl (same p m p' m' (e.trans e'.symm) ▸ List.suffix_rfl)⟩,
  fun none _ L ⟨⟨i, hi⟩, all⟩ => let ⟨_, p, m, _, k⟩ := all i hi; (none p m L k).elim⟩
theorem claims : Claims := ⟨lone, global, threshold, restore, free⟩
end Graupel.Resets.Reach
