import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Cost.SampGaussSuites
namespace Sylvanite.SuiteId
open Nizk
set_option maxRecDepth 8000
variable (s : SuiteId)

protected theorem pkHides {cR} (h : s.suite.PkHides (KeyCfg.sim s.keyOk s.C.hashes) (s.C.simZ s.keyOk) (maskLoss cR)) :
    s.suite.PkHides (KeyCfg.sim s.keyOk s.C.hashes) (Cost.gaussZ s.P.q s.key.J s.gaussC s.gaussB).dist (Cost.execLoss cR) := by
  cases s; exacts [Cost.pkHides_P192T h, Cost.pkHides_V192 h, Cost.pkHides_V192T h, Cost.pkHides_B192 h]

end Sylvanite.SuiteId
