import MoulinMajority.Witness.ResharingOnBytes.Plan
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem kit_ok' : kit.Ok := by
  refine ⟨Witness.trio_ok 2, fun j => ?_, fun j => rfl, fun y m => ?_⟩
  · fin_cases j <;> decide
  · show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
end MoulinMajority.ByteMove.Hand
