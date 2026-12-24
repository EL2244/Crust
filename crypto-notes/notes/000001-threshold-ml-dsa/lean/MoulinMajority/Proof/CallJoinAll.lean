import MoulinMajority.Proof.AlgShift
import MoulinMajority.Proof.CallJoinLines
import MoulinMajority.Proof.Programs.All
import MoulinMajority.Proof.Soundness.All
namespace MoulinMajority.ByteBlame.Road
open MoulinMajority.Linking
theorem lines (whole : KeyConsistent) : Lines := lines_of (stops keeps shifts) whole planned
end MoulinMajority.ByteBlame.Road
