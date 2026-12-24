import Refine.MoulinMajorityFull.Proof.JoinPlanReads
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games
variable {G : Setup}

theorem after_packed (S : Finset (Party G)) (key : KeyInfo) (K s w : ℕ) :
    (Task.batch S key ⟨K, s + 1, w⟩).afterCommit = .batch ((S.sort (· ≤ ·)).take w).toFinset key ⟨K, 0, 0⟩ := rfl

theorem endedL_k0 {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {x : Option ReadyBatch} (hE : EndedL s c H keep x) :
    H.l.task.slots = 0 := by
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := hE
  exact hk

theorem listedAll_ready {r : RunOf G} {l : List (ℕ × Bytes × Bytes)} {t : MoulinMajority.Task G} (h : r.ListedAll l t) (hk : r.kind = 2)
    (hk0 : t.slots = 0) : (r.slots = 0 ∨ r.passed = true) ∧
      ∃ S key K, t = .batch S key K ∧ ∃ x ∈ l, x.1 = key.committee ∧ x.2.2 = r.parts.getD 3 [] := by
  obtain ⟨S, key, K, e, hx, -, hK⟩ := h (Or.inl hk)
  by_cases hs : r.slots = 0
  · rw [if_pos hs] at hK
    subst hK
    refine ⟨Or.inl hs, ?_⟩
    split_ifs at e <;> exact ⟨S, key, _, e, hx⟩
  · obtain ⟨s, hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [if_neg hs, hs'] at hK
    subst hK
    by_cases hp : r.passed = true
    · rw [if_pos hp, after_packed] at e
      exact ⟨Or.inr hp, _, key, _, e, hx⟩
    · rw [if_neg hp] at e
      subst e
      exact absurd hk0 (by simp [Task.slots])
theorem heard_pack (X : Tables) (rn : RunOf G) (cm pr : Bytes) : (rn.heard X cm pr).slots = rn.slots ∧
    (rn.heard X cm pr).w = rn.w ∧ (rn.heard X cm pr).passed = rn.passed := by
  unfold RunOf.heard
  split_ifs
  · exact ⟨rfl, rfl, rfl⟩
  all_goals (unfold RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩)
end Refine.MoulinMajorityFull
