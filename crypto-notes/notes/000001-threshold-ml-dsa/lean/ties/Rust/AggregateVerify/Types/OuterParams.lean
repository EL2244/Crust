-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::outer::params::Level]
    Source: 'aggregate/verify/src/outer/params.rs' -/
structure outer.params.Level where
  k : Std.Usize
  n : Std.Usize
  depth : Std.Usize
  words : Std.Usize
  gq : Std.U32
  t : Std.Usize

/-- [aggregate_verify::outer::params::Params]
    Source: 'aggregate/verify/src/outer/params.rs' -/
structure outer.params.Params where
  ix : Std.U64
  lay : base.Layout
  gm : Std.U32
  levels : alloc.vec.Vec outer.params.Level
  acc_vars : Std.Usize
  payload : Std.Usize
  nonce_bits : Std.Usize

end aggregate_verify
