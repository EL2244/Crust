import QuorumLock.Proof.Opening.Search
/-! # The search always has a run -/
namespace QuorumLock.Opening
variable {M : Type} [DecidableEq M] (rej : M → M → Prop) [DecidableRel rej] (T r0 : ℕ)

theorem exists_trims (W : Finset M) : ∃ W', Trims rej T W W' := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases h : Trimmed rej T W
    · exact ⟨W, .refl, h⟩
    · simp only [Trimmed, not_or, not_forall, not_lt, not_and, not_le] at h
      obtain ⟨hT, u, hu, hc⟩ := h
      obtain ⟨W', h1, h2⟩ := ih (W.erase u) (Finset.erase_ssubset hu)
      exact ⟨W', .head ⟨hT, u, hu, (em _).imp_right hc, rfl⟩ h1, h2⟩

theorem exists_leaf (W : Finset M) : ∃ L, Leaf rej T W L := by
  by_cases h : T ≤ (W \ accusers rej W).card
  · obtain ⟨J, h1, h2⟩ := Finset.exists_subset_card_eq h
    exact ⟨_, .test J h h1 h2⟩
  · exact ⟨_, .skip (not_le.1 h)⟩

theorem exists_loop (W : Finset M) : ∃ L, Loop rej T r0 W L := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases h : T ≤ W.card ∧ ∃ u ∈ W, r0 ≤ (rejecters rej W u).card
    · obtain ⟨hT, u, hu, hr⟩ := h
      obtain ⟨W1, k1⟩ := exists_trims rej T (W \ conflicts rej W u)
      obtain ⟨L1, l1⟩ := exists_leaf rej T W1
      obtain ⟨W2, k2⟩ := exists_trims rej T (W.erase u)
      obtain ⟨L, l⟩ := ih W2 ((trim_sub k2.1).trans_ssubset (Finset.erase_ssubset hu))
      exact ⟨_, .step W u W1 W2 L1 L hT hu hr k1 l1 k2 l⟩
    · obtain ⟨L, l⟩ := exists_leaf rej T W
      exact ⟨L, .stop W L h l⟩

theorem exists_run (W0 : Finset M) (h : T ≤ W0.card) : ∃ L, Run rej T r0 W0 L := by
  obtain ⟨J, h1, h2⟩ := Finset.exists_subset_card_eq h
  obtain ⟨W, k⟩ := exists_trims rej T W0
  obtain ⟨L, l⟩ := exists_loop rej T r0 W
  exact ⟨_, .mk J W L h1 h2 k l⟩

end QuorumLock.Opening
