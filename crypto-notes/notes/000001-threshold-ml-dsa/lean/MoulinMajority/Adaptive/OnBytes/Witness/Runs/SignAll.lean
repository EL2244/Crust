import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignMachTop
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignTop
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.TieTop
/-! # A signing session on the wire with falls -/
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
theorem signs : Signs := Sign.signs_of wiresTied Sign.machine
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
