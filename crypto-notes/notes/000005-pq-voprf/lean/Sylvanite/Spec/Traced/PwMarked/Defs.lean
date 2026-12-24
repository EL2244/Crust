import Sylvanite.Spec.Code.Pw.PlayApi
import Sylvanite.Spec.Uc.Claims
import Sylvanite.TCB.Traces.AppsDecl
import Sylvanite.Spec.Traced.MarksAll
/-!
`HostTr`: the traces of a host's methods, for code games in which each call also shows what the functions of code/pw
pass to `public_*`.
-/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Final.Model Leak

/-- The traces of a host's methods. -/
abbrev HostTr (η K St SK : Type) := (η → Usize → Trace) × (η → stretch.Stretch → Slice U8 → Slice U8 → Trace) ×
  (η → Slice U8 → Trace) × (η → K → Slice U8 → Slice U8 → Trace) × (η → St → Slice U8 → Trace) ×
  (η → SK → Slice U8 → Slice U8 → Trace) × Unit

end Sylvanite.Impl.Pw
