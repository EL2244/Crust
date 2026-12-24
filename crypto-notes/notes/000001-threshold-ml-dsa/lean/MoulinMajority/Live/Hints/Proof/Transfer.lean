import MoulinMajority.Live.Hints.Proof.TransferCore
import MoulinMajority.Live.Hints.Proof.TransferNormal
import MoulinMajority.Live.Hints.Proof.TransferReject
import MoulinMajority.Live.Hints.Proof.TransferTop
/-! # From the attempt to normal vectors -/
namespace MoulinMajority.Live.Hints
theorem core : Core := core_of normalNonce rejectStep
theorem transfer : Transfer := transfer_of core mass
end MoulinMajority.Live.Hints
