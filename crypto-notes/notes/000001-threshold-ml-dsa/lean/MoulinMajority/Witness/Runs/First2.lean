import MoulinMajority.Proof.Findings.Run
import MoulinMajority.Witness.Runs.Bridge
import MoulinMajority.Witness.Runs.CalmTop
import MoulinMajority.Witness.Runs.DepthM
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {β : Type}

theorem shape_eq_done {p : PartySteps G O Q R β} {b : β} (h : shape p = .done b) : p = .done b := by
  cases p <;> simp_all [shape]

theorem batch_first (planned : Planned) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hK : 0 < t.attempts)
    (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ N κ, N ≤ 30 ∧ (∀ j ∈ t.parties, after t j (L t T δ r N) = .done κ) ∧
      ∀ n < N, ∀ j ∈ t.parties, ∀ κ', after t j (L t T δ r n) ≠ .done κ' := by
  obtain ⟨i₀, hi₀⟩ := ht.2.1
  have hF : t.plan.Fits t := planned G hG t ht hk
  have hdone : ∃ κ, after t i₀ (L t T δ r 30) = .done κ := by
    have hA : Find.Agree t (own' t T δ) := agree_ownOf t T (dithOf t δ)
    have hR : Find.Replies t (own' t T δ) (L t T δ r 30) := replies_true t (own' t T δ) r (N := 30) fun _ => haud
    have hlen : (L t T δ r 30).length = 30 := L_length t T δ r 30
    unfold after
    generalize L t T δ r 30 = l at hR hlen
    have hw : Find.Walks (fun _ _ => True) (t.plan.party t i₀) l := Find.walk_member planned hG ht hK hk hA hR hi₀ hb
    have hnf := Find.after_ne_fail _ _ hw
    have hd := Depth.after_not_fly (depth_member t i₀ t.plan hF) (l.map fun r => (r, r.list)) (by simp [hlen])
    cases h : (t.plan.party t i₀).after (l.map fun r => (r, r.list)) with
    | done κ => exact ⟨κ, rfl⟩
    | fail => exact absurd h hnf
    | send m k => exact absurd h (hd m k)
    | ask x _ => exact x.elim
  have hex : ∃ n, ∃ κ, after t i₀ (L t T δ r n) = .done κ := ⟨30, hdone⟩
  obtain ⟨κ, hκ⟩ := Nat.find_spec hex
  have hsame : ∀ n j, shape (after t j (L t T δ r n)) = shape (after t i₀ (L t T δ r n)) := by
    intro n j; simp only [after, shape_after, same_member t j i₀ t.plan]
  refine ⟨Nat.find hex, κ, Nat.find_min' hex hdone, fun j _ => ?_, fun n hn j _ κ' h => ?_⟩
  · have := hsame (Nat.find hex) j; rw [hκ] at this; exact shape_eq_done this
  · have := hsame n j; rw [h] at this
    exact Nat.find_min hex hn ⟨κ', (shape_eq_done this.symm)⟩

theorem batch_early (planned : Planned) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hK : 0 < t.attempts)
    (hnew : t.receivers = ∅) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
    (haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts))
    (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ N κ, 1 < N ∧ N ≤ 30 ∧ Calm t T δ r N ∧ (∀ j ∈ t.parties, after t j (L t T δ r N) = .done κ) ∧
      ∀ n < N, ∀ j ∈ t.parties, ∀ κ', after t j (L t T δ r n) ≠ .done κ' := by
  obtain ⟨N, κ, hN, hd, hmin⟩ := batch_first planned hG t ht hK T δ r haud hb
  obtain ⟨i₀, hi₀⟩ := ht.2.1
  have h1 : 1 < N := by
    by_contra h
    have hd₀ := hd i₀ hi₀
    interval_cases N
    · obtain ⟨k, hk⟩ := after_zero t T δ r i₀; rw [hk] at hd₀; cases hd₀
    · obtain ⟨k, hk⟩ := after_one t T δ r i₀; rw [hk] at hd₀; cases hd₀
  exact ⟨N, κ, h1, hN, calm_of_first t T δ r hC hnew (fun _ => κ) hd hmin, hd, hmin⟩
end MoulinMajority.Witness
