import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.Beside.HandsFrom
/-! # The move beside a corrupt member: HandNfM -/
open MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Moved.Witness
open MoulinMajority.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
theorem trio2_inj (ρ : ℕ) : Set.InjOn (trio 2).point ((trio 2).members ρ : Set (Party (trio 2))) := by
  intro a ha b hb h
  have ha' : a.val / 3 = ρ := by
    have := Finset.mem_coe.1 ha; simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have hb' : b.val / 3 = ρ := by
    have := Finset.mem_coe.1 hb; simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have h' : a.val % 3 = b.val % 3 := by simpa [trio] using h
  apply Fin.ext; omega
theorem trio2_le (ρ : ℕ) : ∀ a ∈ (trio 2).members ρ, (trio 2).point a ≤ 128 := by
  intro a _; simp only [trio]; have := Nat.mod_lt a.val (show 3 > 0 by norm_num); omega
end MoulinMajority.Moved.Witness
