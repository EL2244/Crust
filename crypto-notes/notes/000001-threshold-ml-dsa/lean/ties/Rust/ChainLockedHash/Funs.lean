-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLockedHash.Types
import Rust.ChainLockedHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked_hash

variable [X : Ext]

/-- [chain_locked::prepare::wire::digest]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked_hash.prepare.wire.digest
  (label : Slice Std.U8) (bytes1 : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let x ← mldsa.keccak.Xof.labelled label
  let x1 ← mldsa.keccak.Xof.with x bytes1
  let s ← mldsa.keccak.Xof.finish x1
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

end chain_locked_hash
