import MoulinMajority.Witness.Runs.CalmS
import MoulinMajority.Witness.Runs.Shape
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem after_fly_of {j : Party G} {N n : ℕ} (hn : n < N) {κ : PrepResult G} (hd : after t j (L t T δ r N) = .done κ)
    (hmin : ∀ κ', after t j (L t T δ r n) ≠ .done κ') : ∃ m k, after t j (L t T δ r n) = .send m k := by
  have hsplit : L t T δ r N = L t T δ r n ++ (L t T δ r N).drop n := by
    have : (L t T δ r n) = (L t T δ r N).take n := by
      clear hd hmin
      induction N with
      | zero => omega
      | succ N ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
        · rw [ih h, L_succ, List.take_append_of_le_length (by rw [L_length]; omega)]
        · subst h
          rw [L_succ]; exact (List.take_left' (L_length t T δ r _)).symm
    rw [this, List.take_append_drop]
  have hd' := hd
  rw [after, hsplit, List.map_append, PartySteps.after_append] at hd'
  cases h : after t j (L t T δ r n) with
  | send m k => exact ⟨m, k, rfl⟩
  | done κ' => exact absurd h (hmin κ')
  | fail => simp only [after] at h; rw [h, PartySteps.after_fail] at hd'; cases hd'
  | ask x k => exact x.elim

theorem calm_of_done (hnew : t.receivers = ∅) {N : ℕ} (κ : Party G → PrepResult G)
    (hd : ∀ j ∈ t.parties, after t j (L t T δ r N) = .done (κ j))
    (hmin : ∀ n < N, ∀ j ∈ t.parties, ∀ κ', after t j (L t T δ r n) ≠ .done κ')
    (hentry : ∀ n < N, ∀ i ∈ t.parties, ∀ m k, after t i (L t T δ r n) = .send m k →
      (m.body (ownT T (runAt t T δ r n i))).entry i = (m.body (own' t T δ i)).entry i)
    (hk : t.slots = 0 := by first | rfl | assumption) : Calm t T δ r N := by
  have hev : ∀ n i m k, after t i (L t T δ r n) = .send m k → Calm1 (t.parties ∪ t.receivers) m := by
    intro n i m k h
    have := Every.after (every_member t i t.plan) ((L t T δ r n).map fun r => (r, r.list))
    simp only [after] at h; rw [h] at this; exact this.1
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hi' hj' => ?_, fun n hn i hi m k hm j => ?_⟩
  · obtain ⟨m, k, h⟩ := after_fly_of t T δ r hn (hd j hj) (hmin n hn j hj)
    have h1 := hev n j m k h
    rw [hnew, union_empty] at h1
    exact ⟨m, k, h, h1.1, h1.2.1⟩
  · have hs := congrArg shape hi'
    have hs' := congrArg shape hj'
    simp only [after, shape_after, same_member t i j t.plan] at hs
    simp only [after, shape_after] at hs'
    rw [hs'] at hs
    simp only [shape, PartySteps.send.injEq] at hs
    exact (congrArg Outgoing.echo hs.1).symm
  · rw [(hev n i m k hm).2.2 _ j i]
    exact hentry n hn i hi m k hm
end MoulinMajority.Witness
