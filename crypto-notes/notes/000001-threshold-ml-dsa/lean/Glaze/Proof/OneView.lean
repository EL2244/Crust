import Glaze.Proof.Totals

/-! # One signer that checks all other proofs, and the cheaters' part of a true total -/
noncomputable section
namespace Glaze.Proof
open Finset Common Classical Glaze

lemma mem_before_all {n : ℕ} [NeZero n] {i j : ZMod n} (h : j ≠ i) : j ∈ before (n - 1) i := by
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨hc, hi⟩ := (ring n (n - 1) (by omega)).1 i
  have e : before (n - 1) i = univ.erase i :=
    eq_of_subset_of_card_le (fun k hk => mem_erase.2 ⟨fun e => hi (e ▸ hk), mem_univ _⟩)
      (by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, hc])
  rw [e]; exact mem_erase.2 ⟨h, mem_univ _⟩

theorem oneView : OneView := by
  intro n _ F Pool Content K Label _ s hon hsound i hi own pass hlink hfit
  have pairs : ∀ j, ∃ θ, (j ∉ s.cheaters → θ = s.score j) ∧
      (j ∈ s.cheaters → s.relation (s.view i).pool (s.view i).content (s.view i).attempt j θ) ∧
      (s.view i).list j = (s.entriesAt i).pair (s.tossAt i) j θ := by
    intro j
    by_cases hj : j ∈ s.cheaters
    · obtain ⟨θ, h1, h2⟩ := hsound i hi j hj (pass.2.2.2 j (mem_before_all fun e => hi (e ▸ hj)))
      exact ⟨θ, fun h => absurd hj h, fun _ => h1, h2⟩
    · refine ⟨s.score j, fun _ => rfl, fun h => absurd h hj, ?_⟩
      by_cases e : j = i
      · rw [e, pass.1, hon i hi]
      · exact own j hj (pass.2.2.2 j (mem_before_all e))
  choose θ h1 h2 h3 using pairs
  have hsum : ∑ j, ((s.view i).list j).2 = (s.entriesAt i).link (s.tossAt i) := pass.2.1.trans hlink
  have hcoin : ∑ j, (s.entriesAt i).hashedCoin j = (s.entriesAt i).coin := by
    by_contra hne
    refine hfit ⟨sub_ne_zero.2 hne, fun t => ?_⟩
    have := congrFun hsum t
    simp only [h3, Entries.pair, Entries.link, Finset.sum_apply, sum_add_distrib, ← mul_sum] at this
    simp only [Entries.off]
    linear_combination this
  refine ⟨θ, h1, h2, ?_, pass.2.2.1⟩
  simp only [Scene.total, h3, Entries.pair, sum_add_distrib, hcoin]
  ring

theorem provedTotal : ProvedTotal := by
  intro n _ F Pool Content K Label _ s i u B ε β lo hi ξ ⟨θ, h1, h2, h3, _⟩ hrel
  obtain ⟨a, ha, hb⟩ := cheatersTotal n F s.cheaters θ u B ε β lo hi ξ fun j hj =>
    ⟨(hrel j hj).1, (hrel j hj).2.1, (hrel j hj).2.2 _ (h2 j hj)⟩
  refine ⟨a, ?_, hb⟩
  rw [h3, ← sum_add_sum_compl s.cheaters, ha, sum_congr rfl fun j hj => h1 j (mem_compl.1 hj)]
  ring

end Glaze.Proof
