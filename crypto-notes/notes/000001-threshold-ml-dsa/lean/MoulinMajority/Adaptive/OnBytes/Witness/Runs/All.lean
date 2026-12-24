import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandMachTop
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.HandTop
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignAll
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.TieTop
/-! # The runs on the wire with falls -/
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs.Top
theorem reshares : Reshares := MoulinMajority.ByteMove.Hand.Carried.reshares_of wiresTied Hand.machine
theorem signs : Signs := Runs.signs
end MoulinMajority.Adaptive.OnBytes.Witness.Runs.Top
