import MoulinHelped.Witness.Controls.RunShowCopyHalfOwn
import MoulinHelped.Witness.Controls.RunShowCopyHalfTake
import MoulinHelped.Witness.Runs.CalmS
import MoulinHelped.Witness.Runs.Shape
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable (t : Task G3) (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3)

theorem after_fly_ofC {j : Party G3} {N n : ℕ} (hn : n < N) {κ : PrepResult G3} (hd : Witness.after t j (LC t T δ r N) = .done κ)
    (hmin : ∀ κ', Witness.after t j (LC t T δ r n) ≠ .done κ') : ∃ m k, Witness.after t j (LC t T δ r n) = .send m k := by
  have hsplit : LC t T δ r N = LC t T δ r n ++ (LC t T δ r N).drop n := by
    have : (LC t T δ r n) = (LC t T δ r N).take n := by
      clear hd hmin
      induction N with
      | zero => omega
      | succ N ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
        · rw [ih h, LC_succ, List.take_append_of_le_length (by rw [LC_length]; omega)]
        · subst h
          rw [LC_succ]; exact (List.take_left' (LC_length t T δ r _)).symm
    rw [this, List.take_append_drop]
  have hd' := hd
  rw [Witness.after, hsplit, List.map_append, PartySteps.after_append] at hd'
  cases h : Witness.after t j (LC t T δ r n) with
  | send m k => exact ⟨m, k, rfl⟩
  | done κ' => exact absurd h (hmin κ')
  | fail => simp only [Witness.after] at h; rw [h, PartySteps.after_fail] at hd'; cases hd'
  | ask x k => exact x.elim

theorem entry_earlyC (hk : t.slots = 0) {n : ℕ} {i : Party G3} {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)}
    (hm : Witness.after t i (LC t T δ r n) = .send m k) :
    (m.body (ownT T (runAtC t T δ r n i))).entry i = (m.body (ownC t T δ i)).entry i := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · obtain ⟨k', hk'⟩ := member_first t i
      simp only [Witness.after, LC, replies, List.map_nil, PartySteps.after_nil, hk'] at hm
      obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm; rfl
    · obtain ⟨k', hk'⟩ := afterC_one t T δ r hk i; rw [hk'] at hm; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm; rfl
  · rw [own_ge_twoC t T δ r hk h i]

theorem calm_of_doneC (hk : t.slots = 0) (hnew : t.receivers = ∅) {N : ℕ} (κ : Party G3 → PrepResult G3)
    (hd : ∀ j ∈ t.parties, Witness.after t j (LC t T δ r N) = .done (κ j))
    (hmin : ∀ n < N, ∀ j ∈ t.parties, ∀ κ', Witness.after t j (LC t T δ r n) ≠ .done κ') : CalmC t T δ r N := by
  have hev : ∀ n i m k, Witness.after t i (LC t T δ r n) = .send m k → Calm1 (t.parties ∪ t.receivers) m := by
    intro n i m k h
    have := Every.after (every_member t i t.plan) ((LC t T δ r n).map fun r => (r, r.list))
    simp only [Witness.after] at h; rw [h] at this; exact this.1
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hi' hj' => ?_, fun n hn i hi m k hm j => ?_⟩
  · obtain ⟨m, k, h⟩ := after_fly_ofC t T δ r hn (hd j hj) (hmin n hn j hj)
    have h1 := hev n j m k h
    rw [hnew, union_empty] at h1
    exact ⟨m, k, h, h1.1, h1.2.1⟩
  · have hs := congrArg shape hi'
    have hs' := congrArg shape hj'
    simp only [Witness.after, shape_after, same_member t i j t.plan] at hs
    simp only [Witness.after, shape_after] at hs'
    rw [hs'] at hs
    simp only [shape, PartySteps.send.injEq] at hs
    exact (congrArg Outgoing.echo hs.1).symm
  · rw [(hev n i m k hm).2.2 _ j i]
    exact entry_earlyC t T δ r hk hm
end MoulinHelped.Ablation.Game
