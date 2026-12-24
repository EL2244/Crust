import Sylvanite.Spec.Code.ReduceTableCode
import Sylvanite.Spec.Math.Cost.Mid
import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
import Sylvanite.Spec.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Lemmas.Math.Protocol.Decrypt
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Math.Oracle.Tape
import Sylvanite.Spec.Math.Live.RateDefs
import Sylvanite.Spec.Math.Protocol.Bytes.Full
import Sylvanite.Spec.Cost.Omu
/-! An arm asks for the strings that its body asks for, and a plain operation asks for none. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Impl Leak _root_.Sylvanite.Comp

@[simp] theorem asked_arm (i t) : asked (Tr.arm i t) = asked t := rfl
@[simp] theorem asked_op : asked [.op] = [] := rfl
end Sylvanite.Cost
