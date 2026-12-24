import Sylvanite.TCB.Traces.AppsDecl
import Sylvanite.Spec.Traced.Marks
import Sylvanite.Spec.Lemmas.Code.Tokens.Bytes
import Sylvanite.Spec.Tokens.Sha256
import Sylvanite.Spec.Code.Tokens.View
import Sylvanite.Spec.Math.Tokens.JsonModel
import Sylvanite.Spec.Math.Tokens.Record
/-! An arm and a plain operation declassify nothing. -/
open Aeneas Aeneas.Std Result sylvanite_tokens sylvanite_core.Shipped

namespace Sylvanite.LeakCode.Tokens
open Impl Leak Leak.Of.sylvanite_tokens Classical

@[simp] theorem pubs_arm (i t) : pubs (Tr.arm i t) = pubs t := rfl
@[simp] theorem pubs_op : pubs [.op] = [] := rfl
end Sylvanite.LeakCode.Tokens
