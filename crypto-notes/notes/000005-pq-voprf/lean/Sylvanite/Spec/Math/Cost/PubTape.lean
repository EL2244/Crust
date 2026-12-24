import Sylvanite.Spec.Math.Nizk.RomZkSlots
import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Spec.Lemmas.Math.Oracle.EagerMore
import Sylvanite.Spec.Protocol
/-! `TLog`: logs of the queries and answers of the proof oracle. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Privacy Sylvanite.Comp Suite

namespace Nizk
variable {St Msg Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)]
abbrev TLog (St Msg Leaf D X : Type) := Log (Q St Msg Leaf D) (Ans St Msg Leaf D X)

end Nizk
end Sylvanite
