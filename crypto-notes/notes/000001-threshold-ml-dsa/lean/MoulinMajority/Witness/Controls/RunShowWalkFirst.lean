import MoulinMajority.Witness.Runs.First2
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem walk_batch_first (planned : Planned) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hK : 0 < t.attempts) (hk : t.slots = 0)
    (T : Table G) (d : Party G → ℕ → Pair) (r : ℕ → Broadcast G)
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hb : ¬ Find.Bad t (Find.totals t (ownOf t T d))) :
    ∃ N κ, N ≤ 30 ∧ (∀ j ∈ t.parties, after t j (replies t (ownOf t T d) r N) = .done κ) ∧
      ∀ n < N, ∀ j ∈ t.parties, ∀ κ', after t j (replies t (ownOf t T d) r n) ≠ .done κ' := by
  obtain ⟨i₀, hi₀⟩ := ht.2.1
  have hF : t.plan.Fits t := planned G hG t ht hk
  have hdone : ∃ κ, after t i₀ (replies t (ownOf t T d) r 30) = .done κ := by
    have hA : Find.Agree t (ownOf t T d) := agree_ownOf t T d
    have hR : Find.Replies t (ownOf t T d) (replies t (ownOf t T d) r 30) :=
      replies_true t (ownOf t T d) r (N := 30) fun _ => haud
    have hlen : (replies t (ownOf t T d) r 30).length = 30 := replies_length t (ownOf t T d) r 30
    unfold after
    generalize replies t (ownOf t T d) r 30 = l at hR hlen
    have hw : Find.Walks (fun _ _ => True) (t.plan.party t i₀) l := Find.walk_member planned hG ht hK hk hA hR hi₀ hb
    have hnf := Find.after_ne_fail _ _ hw
    have hd := Depth.after_not_fly (depth_member t i₀ t.plan hF) (l.map fun r => (r, r.list)) (by simp [hlen])
    cases h : (t.plan.party t i₀).after (l.map fun r => (r, r.list)) with
    | done κ => exact ⟨κ, rfl⟩
    | fail => exact absurd h hnf
    | send m k => exact absurd h (hd m k)
    | ask x _ => exact x.elim
  have hex : ∃ n, ∃ κ, after t i₀ (replies t (ownOf t T d) r n) = .done κ := ⟨30, hdone⟩
  obtain ⟨κ, hκ⟩ := Nat.find_spec hex
  have hsame : ∀ n j, shape (after t j (replies t (ownOf t T d) r n)) =
      shape (after t i₀ (replies t (ownOf t T d) r n)) := by
    intro n j; simp only [after, shape_after, same_member t j i₀ t.plan]
  refine ⟨Nat.find hex, κ, Nat.find_min' hex hdone, fun j _ => ?_, fun n hn j _ κ' h => ?_⟩
  · have := hsame (Nat.find hex) j; rw [hκ] at this; exact shape_eq_done this
  · have := hsame n j; rw [h] at this
    exact Nat.find_min hex hn ⟨κ', (shape_eq_done this.symm)⟩
end MoulinMajority.Witness
