import MoulinCores.Proof.Wire.FirstBoard.Join
import MoulinCores.Proof.Wire.FirstBoard.Pads
import MoulinCores.Proof.Wire.FirstBoard.Hands
import MoulinCores.Proof.Wire.FirstBoard.Tags.Early
import MoulinCores.Proof.Wire.FirstBoard.Screens.Late
import MoulinCores.Proof.Wire.FirstBoard.Locks
import MoulinCores.Proof.Wire.FirstBoard.Last.Tie

/-! # All steps on the board of the first kind -/
namespace MoulinCores.Wire.First

theorem stepBoard : StepBoard := fun _ _ panel C C' _ D _ _ hp hR hC hf hD =>
  have F : Mid.Fine panel C C' _ := ⟨hp, hR, hC, hf⟩
  Mid.join F (Mid.pads panel C C') (Mid.hands F) (Mid.tags F) (Mid.screens F) (Mid.locks F) (Mid.last panel C C' F) D hD

end MoulinCores.Wire.First
