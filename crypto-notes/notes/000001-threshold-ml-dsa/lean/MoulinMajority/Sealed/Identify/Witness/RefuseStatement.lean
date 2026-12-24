import MoulinMajority.Sealed.Identify.Refusals
import MoulinMajority.Sealed.Identify.Witness.RunStatement
/-! # The event on refusals can be met

In the run of `Witness/SeatStatement` in which no challenge passes the filter, the phase ends with no finding and counts as a refusal within the budget. The limits are those of that
file: three honest parties, a plain batch, and constant hashes. The run has one refusal in two batches, and its set-up does not meet the premise on room. No run has two refusals,
a corrupt party, a packed batch or an attempt that the rejection test refuses. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (types startsBatch)

/-- One refusal has a chance above 0. -/
def Refuses : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (r : Request (types G Unit)) (m : Bytes),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧
  0 < (model D).adv (.random (Oracle.law G)) G.corrupt (refusals m 1) ((calm D a r).kept dec 2)
end MoulinMajority.Sealed.Identify
