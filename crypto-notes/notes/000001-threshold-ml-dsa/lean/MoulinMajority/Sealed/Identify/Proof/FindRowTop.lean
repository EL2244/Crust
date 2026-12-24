import MoulinMajority.Sealed.Identify.Proof.FindRow
import MoulinMajority.Sealed.Identify.Proof.FindRowWalk
import MoulinMajority.Sealed.Identify.Proof.FindRowLaw
import MoulinMajority.Sealed.Identify.Proof.FindRowJudge
/-! # The rows of the audit: the step -/
namespace MoulinMajority.Sealed.Identify.Row
theorem rows : Rows := rows_of walks spread judges
end MoulinMajority.Sealed.Identify.Row
