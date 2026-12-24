import LowerBounds.Votes.Proof.OneHop
/-! # A node that bears any `f` silent peers reads every peer -/
noncomputable section
namespace LowerBounds.Votes.OneHop
open Classical Finset MeasureTheory
open scoped ENNReal

theorem each_holds : ClaimEach := by
  intro N Ω Msg Sig V f ε η hN hf hR hS hL j hj
  have hc : V.peers.card = N - 2 := card_peers V
  obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (s := V.peers.erase j) (n := f)
    (by rw [card_erase_of_mem hj, hc]; omega)
  have hFp : F ⊆ V.peers := hF.trans (erase_subset _ _)
  have hjF : j ∉ F := fun h => (notMem_erase j V.peers) (hF h)
  have hjK : j ∈ V.peers \ F := mem_sdiff.2 ⟨hj, hjF⟩
  have hK : ((V.peers \ F).erase j).card + 2 < 2 * f + 1 := by
    rw [card_erase_of_mem hjK, card_sdiff_of_subset hFp, hc, hFc]; omega
  have cover : {ω | j ∉ V.signers ω} ⊆ {ω | V.accepts ω (V.onlyFrom ((V.peers \ F).erase j) ω)} ∪
      {ω | ¬ V.accepts ω (V.onlyFrom (V.peers \ F) ω)} := by
    intro ω hω
    by_cases ha : V.accepts ω (V.onlyFrom (V.peers \ F) ω)
    · left
      have h0 : V.recovers ω j (V.sent ω j) = ∅ := by
        by_contra hne; exact hω (mem_filter.2 ⟨hj, hne⟩)
      have e : V.onlyFrom (V.peers \ F) ω j = V.sent ω j := by simp [View.onlyFrom, hjF]
      have h3 := hR ω _ j hj e (by rw [e]; exact h0) ha
      show V.accepts ω _
      convert h3 using 1
      funext i
      by_cases hi : i = j
      · subst hi; simp [View.onlyFrom, hj]
      · simp [View.onlyFrom, Function.update_of_ne hi, hi]
    · right; exact ha
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add
    (hS _ ((erase_subset _ _).trans sdiff_subset) hK) (hL F hFp hFc)))

theorem bytesEach_holds : ClaimBytesEach :=
  ⟨(ways_le 25 23 _ 0 (20 * 23) (by norm_num) (choose_le _ _ _ (by norm_num))).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)),
    (ways_le 100 98 _ 0 (22 * 98) (by norm_num) (choose_le _ _ _ (by norm_num))).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))⟩

end LowerBounds.Votes.OneHop
