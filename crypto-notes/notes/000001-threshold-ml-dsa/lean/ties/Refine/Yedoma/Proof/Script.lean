import Refine.Yedoma.Proof.Script.Follow
import Refine.Yedoma.Statement.Rounds
import Refine.Yedoma.Proof.Script.AsModel
import Refine.Yedoma.Proof.Script.ReturnsNext
namespace Refine.Yedoma.Proof
theorem scriptFollows : Sign.ScriptFollows := Sign.follows
theorem scriptReturns : Sign.ScriptReturns := Sign.returns
theorem scriptWaits : Sign.ScriptWaits := Sign.waits
theorem scriptAsModel : Sign.ScriptAsModel := Sign.Model.asModel
end Refine.Yedoma.Proof
