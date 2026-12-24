-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.ApiNeed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::api::need::{aggregate_verify::api::need::Need}::valid]:
    Source: 'aggregate/verify/src/api/need.rs' -/
def _root_.aggregate_verify.api.need.Need.valid (self : api.need.Need) : Result Bool := do
  match self with
  | api.need.Need.MoreThan a b => ok (a < b)
  | api.need.Need.AtLeast _ => ok true

/-- [aggregate_verify::api::need::{aggregate_verify::api::need::Need}::met]:
    Source: 'aggregate/verify/src/api/need.rs' -/
def _root_.aggregate_verify.api.need.Need.met
  (self : api.need.Need) (w : Std.U64) (t : Std.U64) : Result Bool := do
  match self with
  | api.need.Need.MoreThan a b =>
    if a < b
    then
      let i ← lift (core.convert.num.FromU128U64.from w)
      let i1 ← lift (core.convert.num.FromU128U32.from b)
      let i2 ← i * i1
      let i3 ← lift (core.convert.num.FromU128U64.from t)
      let i4 ← lift (core.convert.num.FromU128U32.from a)
      let i5 ← i3 * i4
      ok (i2 > i5)
    else ok false
  | api.need.Need.AtLeast x => let i ← base.number x
                               ok (w >= i)

end aggregate_verify
