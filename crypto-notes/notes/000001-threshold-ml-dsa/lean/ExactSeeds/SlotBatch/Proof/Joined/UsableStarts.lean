import ExactSeeds.SlotBatch.Proof.Joined.Rel
/-! # The first states of the two games stand side by side -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup

theorem starts : Starts := by
  intro Γ G J h H E C cap a s hid k S
  refine ⟨rfl, ?_, ?_, rfl, fun i => ?_, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [Left.start, first, Inner.start]
  · constructor <;> simp [Left.start, Right.start, first, Inner.start, Protocol.State.start, SlotRuns.Engine.Mem.start]
  · refine ⟨⟨rfl, rfl⟩, ?_, .nil, ?_, ?_, ?_, .nil, ?_⟩
    · simp [Left.start, Right.start, State.start, Protocol.State.start]
    · simp [Left.start, State.start]
    · simp [Left.start, first, Inner.start]
    · constructor <;> simp [Left.start, Right.start, State.start, Protocol.State.start]
    · constructor <;> simp [Left.start, State.start, Protocol.State.start]
  all_goals simp [Left.start, Right.start, first, Inner.start, State.start, Protocol.State.start, SlotRuns.Engine.Mem.start, Closed]
end ExactSeeds.SlotBatch.Joined.Proof
