import OutsideTables.Proof.Wire.Ties.Answer
import OutsideTables.Proof.Wire.Ties.Calls
import OutsideTables.Proof.Wire.Ties.Hand
import OutsideTables.Proof.Wire.Ties.Join
import OutsideTables.Proof.Wire.Ties.Moves
import OutsideTables.Proof.Wire.Ties.Quiet
import OutsideTables.Proof.Wire.Ties.Rare
import OutsideTables.Proof.Wire.Ties.Respond

/-! # From the board without screens to the code of the translator -/
namespace OutsideTables.Wire
open Ties

theorem stepTies : StepTies :=
  stepTies_of (swap_of swapCalls (swapHand touching) swapEarly (swapQuiet touching) (swapAnswer touching) (swapRespond touching)) moves rare

end OutsideTables.Wire
