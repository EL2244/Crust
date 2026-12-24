import MoulinUnaided.Statement.Joined
/-! # The committees of the list are fit for the corrupt set exactly if they are fit for no corrupt party -/
namespace MoulinUnaided.Joined
open Common Common.Threshold Moulin Finset Classical
theorem com_blind {Z : Members} {C : Finset ℕ} (h : Z.Ok C) (ρ : ℕ) :
    MoulinUnaided.Fit (· ∈ C) (Z.com ρ) ↔ MoulinUnaided.Fit (fun _ => False) (Z.com ρ) := by
  rcases h.2 ρ with f | ⟨e, a, b⟩
  · refine ⟨fun _ => ⟨f.1, f.2.1, f.2.2.1, ?_⟩, fun _ => f⟩
    have := f.1; simp; omega
  · have : ∀ bad, ¬ MoulinUnaided.Fit bad (Z.com ρ) := fun bad g => by
      have g1 := g.1; have g2 := g.2.1; rw [e] at g2; simp at g2; omega
    exact ⟨fun g => (this _ g).elim, fun g => (this _ g).elim⟩
theorem task_blind {Z : Members} {C : Finset ℕ} {R : ℕ} (h : Z.Ok C) (key) (t : Job Z C R) :
    (taskOf key t).Fit (· ∈ C) ↔ (taskOf key t).Fit (fun _ => False) := by
  unfold taskOf; split <;> simp only [Task.Fit, com_blind h]
end MoulinUnaided.Joined
