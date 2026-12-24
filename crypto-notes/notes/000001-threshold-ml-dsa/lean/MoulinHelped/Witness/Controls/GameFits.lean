import MoulinHelped.Proof.Check.Sized
import MoulinHelped.Witness.Controls.GamePlan
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem sized0 : P0.Sized := Plan.sized_of P0 (by decide) (by decide)
theorem keepers_sub {G : Setup} (t : Task G) : t.signers ⊆ t.parties := by
  cases t <;> simp [Task.signers, Task.parties, filter_subset]
theorem small_of (G : Setup) (h : G.n ≤ 128) : ∀ ρ, #(G.members ρ) ≤ 128 := fun _ =>
  (card_le_univ _).trans (by simpa using h)
theorem fits0 : Fits0 := by
  intro G hG t ht hk0
  have hK : #t.signers ≤ 128 := (card_le_card ((keepers_sub t).trans ht.1)).trans (hG _)
  have hs := P0.sum_le (by decide)
  have hk : t.attempts ≤ 32 := by
    cases t with
    | batch S k K => exact ht.2.2.2.2.1
    | keygen _ => exact Nat.zero_le _
    | reshare _ _ _ => exact Nat.zero_le _
  refine ⟨sized0, ⟨by simp [ρ0, P0], by simp [ρ0, P0], ?_, by simp [ρ0, P0], by simp [ρ0, P0]⟩,
    ⟨?_, by simp [ρ0, P0], ?_, fun _ => by simp [ρ0, P0], fun _ => ?_⟩, ?_, hk0⟩
  · have h0 : P0.signs = 0 := rfl
    have h1 : P0.masks = 0 := rfl
    cases t with
    | reshare _ _ _ => simp [Plan.count]
    | keygen _ => simp only [ρ0, Plan.count, Bool.false_eq_true, ite_false]; omega
    | batch _ _ _ => simp only [ρ0, Plan.count, Bool.false_eq_true, ite_false]; omega
  · show 5632 * t.attempts ≤ 180224; omega
  · show 5632 * t.attempts ≤ 262144; omega
  · show 5632 * t.attempts + (1536 + (8 + 8 * #t.signers) * t.attempts) ≤ 262144
    have := Nat.mul_le_mul (by omega : 8 + 8 * #t.signers ≤ 1032) hk
    omega
  · intro y r
    refine ⟨fun x k => ?_, fun τ h => by simp at h⟩
    intro v v' hv
    by_cases hx : x = .keyMask ∧ k = 0
    · simp only [if_pos hx]
      exact hv true 0 (by simp [ρ0, P0])
    · simp only [if_neg hx]; rfl

theorem above4 : Above4 := by
  intro G
  refine ⟨fun a s => ?_, ⟨fun s => rfl, fun a s h => ?_, fun e s h r hr => ?_, fun x s h r hr => ?_⟩, fun e o s h => ?_⟩
  · simp only [pay4]; split_ifs <;> simp
  · simp only [U4] at h; simp [pay4, h]
  · simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
  · cases x with
    | ora z => simp only [U4, PMF.support_map] at hr ⊢; obtain ⟨y, -, rfl⟩ := hr; exact h
    | look => simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | next _ _ _ => simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | sign _ _ _ => simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastSign _ _ _ _ => simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | fastNext _ _ _ => simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
    | peek _ _ => simp only [U4, PMF.support_pure] at hr ⊢; rw [hr]; exact h
  · simp only [Kin] at h
    simp only [U4]
    by_cases hn : e.transcript.task.receivers = ∅
    · rw [if_pos hn] at h; rw [h]
    · simp [hn]

theorem mem_G4_on {ρ : ℕ} {j : Party G4} : j ∈ G4.members ρ ↔ ρ = 0 := by
  exact ⟨fun h => (mem_filter.1 h).2.symm, fun h => mem_filter.2 ⟨mem_univ _, h.symm⟩⟩
theorem G4_on_zero : G4.members 0 = univ := by ext j; simp [mem_G4_on]
theorem G4_on_ne {ρ : ℕ} (h : ρ ≠ 0) : G4.members ρ = ∅ := by ext j; simp [mem_G4_on, h]
theorem card_C4 : #(G4.members 0 ∩ G4.corrupt) = 2 := by rw [G4_on_zero, univ_inter]; rfl
theorem plus4 : Plus G4 := by
  refine ⟨fun j => ⟨by simp [G4], by have := j.2; simp only [G4] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; simp only [G4]; exact Nat.succ_lt_succ hab
  · by_cases hρ : ρ = 0
    · subst hρ; rw [card_C4]; simp [G4]
    · rw [G4_on_ne hρ]; simp
  · by_cases hρ : ρ = 0
    · subst hρ; right
      refine ⟨by simp [G4], by rw [G4_on_zero, Finset.card_univ, Fintype.card_fin]; simp [G4, Setup.minBatch], rfl⟩
    · left; exact G4_on_ne hρ
theorem admits4 : Admits4 := by
  refine ⟨by simp only [okC]; exact plus4, fun h => ?_⟩
  have := (h.2 0).2.1
  rw [card_C4] at this
  simp [G4] at this
end MoulinHelped.Ablation.Game
