-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLockedExt.Types
import Rust.ChainLockedExt.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked_ext

variable [X : Ext]

/-- [chain_locked::ext::LISTS]
    Source: 'locked/src/ext.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked_ext.ext.LISTS : chain_relay.layout.Lists :=
  {
    before := 1#usize,
    width := 2#usize,
    after := 0#usize,
    part := chain_core.SIGNATURE,
    offset := 1#usize
  }

/-- [chain_locked::ext::frame]:
    Source: 'locked/src/ext.rs' -/
def _root_.chain_locked_ext.ext.frame
  (n : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  chain_relay.layout.Lists.Insts.Chain_relayLayoutLayout.frame ext.LISTS n body

end chain_locked_ext
