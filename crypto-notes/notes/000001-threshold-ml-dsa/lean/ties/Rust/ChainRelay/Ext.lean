-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

/-- The calls that leave the translated code. -/
class Ext where
  /-- chain_relay::ext::within -/
  ext_within : bytes.bytes.Bytes → Slice Std.U8 → Result bytes.bytes.Bytes

variable [X : Ext]

def _root_.chain_relay.ext.within := @X.ext_within

end chain_relay
