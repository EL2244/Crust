import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.CallJoinLines
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Proof.Soundness.All
namespace MoulinHelped.ByteBlame.Road
open MoulinHelped.Linking
theorem lines (whole : KeyConsistent) : Lines := lines_of (stops keeps shifts) whole planned
end MoulinHelped.ByteBlame.Road
