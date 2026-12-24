-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::error::{impl core::convert::From<moulin_mpc::error::Abort> for graupel_keygen::error::Abort}::from]:
    Source: 'graupel/keygen/src/error.rs' -/
def _root_.graupel_keygen.error.Abort.Insts.CoreConvertFromAbort.from
  (abort : moulin_mpc.error.Abort) : Result error.Abort := do
  ok (error.Abort.Engine abort)

/-- Trait implementation: [graupel_keygen::error::{impl core::convert::From<moulin_mpc::error::Abort> for graupel_keygen::error::Abort}]
    Source: 'graupel/keygen/src/error.rs' -/
@[reducible]
def _root_.graupel_keygen.error.Abort.Insts.CoreConvertFromAbort : core.convert.From error.Abort
  moulin_mpc.error.Abort := {
  «from» := error.Abort.Insts.CoreConvertFromAbort.from
}

/-- [graupel_keygen::error::check]:
    Source: 'graupel/keygen/src/error.rs' -/
def _root_.graupel_keygen.error.check
  (abort : error.Abort) (holds : Bool) :
  Result (core.result.Result Unit error.Abort)
  := do
  if holds
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err abort)

/-- [graupel_keygen::error::{graupel_keygen::error::Abort}::by_chance]:
    Source: 'graupel/keygen/src/error.rs' -/
def _root_.graupel_keygen.error.Abort.by_chance (self : error.Abort) : Result Bool := do
  match self with
  | error.Abort.Committee => ok false
  | error.Abort.Engine abort => moulin_mpc.error.Abort.by_chance abort
  | error.Abort.KeyRefused => ok true
  | error.Abort.Table _ => ok true
  | error.Abort.OwnWidth => ok true
  | error.Abort.LongErrors => ok true
  | error.Abort.LongMasks => ok true
  | error.Abort.FarGamma => ok true
  | error.Abort.FalseClaim => ok true
  | error.Abort.FalseShares => ok false

end graupel_keygen
