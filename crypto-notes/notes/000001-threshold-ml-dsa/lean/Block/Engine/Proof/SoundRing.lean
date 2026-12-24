import Block.Engine.Proof.SoundPlan
import Moulin.Proof.Engine.SoundRing
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.card_on)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
variable {G : Setup} {ι : Type} {d N M : ℕ} {x y γ : O}

theorem Fit.mem {D : Scene G} {j : Party G} (h : Fit D j) : j ∈ D.t.old \ G.C := by
  have := List.mem_of_mem_head? (Option.mem_def.2 h.head)
  simpa [honest] using this
theorem Fit.card {D : Scene G} {j : Party G} (h : Fit D j) : D.T ≤ 128 := by
  have ht := h.task.2
  unfold Scene.T Task.old
  split <;> rename_i hk <;> rw [hk] at ht
  · exact card_on h.setup _
  · exact (card_le_card ht.1).trans (card_on h.setup _)
  · exact (card_le_card ht.1).trans (card_on h.setup _)
end MoulinBlock.Engine.Sound
