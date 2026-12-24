-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

/-- The calls that leave the translated code. -/
class Ext where
  [toChain : chain_core.Ext]
  [toFreshet : freshet.Ext]
  /-- chain_locked::ext::frame -/
  ext_frame : Std.Usize → Slice Std.U8 → Result (Option (alloc.vec.Vec Std.U8))
  /-- chain_locked::ext::shape -/
  ext_shape : Std.Usize → Slice Std.U8 → Result (Option chain_relay.layout.Shape)
  /-- chain_locked::prepare::wire::digest -/
  prepare_wire_digest : Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 48#usize)

attribute [instance_reducible, instance] Ext.toChain Ext.toFreshet

variable [X : Ext]

def _root_.chain_locked.ext.frame := @X.ext_frame

def _root_.chain_locked.ext.shape := @X.ext_shape

def _root_.chain_locked.prepare.wire.digest := @X.prepare_wire_digest

end chain_locked
