-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainFields.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_fields

/-- The calls that leave the translated code. -/
class Ext extends toVarveKeys : varve_keys.Ext where
  /-- chain_prepared::codec::first -/
  codec_first : Std.Usize → Slice Std.U8 → Result (Option (votes.Certificate × Std.Usize))
  /-- chain_prepared::codec::encoded -/
  codec_encoded : votes.Certificate → Result (alloc.vec.Vec Std.U8)

variable [X : Ext]

def _root_.chain_fields.codec.first := @X.codec_first

def _root_.chain_fields.codec.encoded := @X.codec_encoded

end chain_fields
