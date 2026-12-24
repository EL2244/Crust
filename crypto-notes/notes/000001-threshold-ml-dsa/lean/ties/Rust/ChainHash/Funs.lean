-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_hash

/-- [chain_core::ext::verify]:
    Source: 'core/src/ext.rs' -/
def _root_.chain_hash.ext.verify
  (key : Slice Std.U8) (message : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  let b ← mldsa.listed.filled mldsa.params.Set.MlDsa65 key
  if b
  then
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    mldsa.verify.verify mldsa.params.Set.MlDsa65 key s message signature
  else ok false

/-- [chain_core::hash::labelled]:
    Source: 'core/src/hash.rs' -/
def _root_.chain_hash.hash.labelled
  (label1 : Slice Std.U8) (data : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let x ← mldsa.keccak.Xof.labelled label1
  let x1 ← mldsa.keccak.Xof.with x data
  let s ← mldsa.keccak.Xof.finish x1
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [chain_core::hash::committee]:
    Source: 'core/src/hash.rs' -/
def _root_.chain_hash.hash.committee
  (encoding : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 108#u8,
        105#u8, 115#u8, 116#u8, 115#u8, 47#u8, 99#u8, 111#u8, 109#u8, 109#u8,
        105#u8, 116#u8, 116#u8, 101#u8, 101#u8
        ]))
  hash.labelled s encoding

/-- [chain_core::hash::identity]:
    Source: 'core/src/hash.rs' -/
def _root_.chain_hash.hash.identity
  (identity_key : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 108#u8,
        105#u8, 115#u8, 116#u8, 115#u8, 47#u8, 105#u8, 100#u8, 101#u8, 110#u8,
        116#u8, 105#u8, 116#u8, 121#u8
        ]))
  hash.labelled s identity_key

/-- [chain_core::hash::header]:
    Source: 'core/src/hash.rs' -/
def _root_.chain_hash.hash.header
  (encoding : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 108#u8,
        105#u8, 115#u8, 116#u8, 115#u8, 47#u8, 104#u8, 101#u8, 97#u8, 100#u8,
        101#u8, 114#u8
        ]))
  hash.labelled s encoding

/-- [chain_core::hash::data]:
    Source: 'core/src/hash.rs' -/
def _root_.chain_hash.hash.data (bytes1 : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 108#u8,
        105#u8, 115#u8, 116#u8, 115#u8, 47#u8, 100#u8, 97#u8, 116#u8, 97#u8
        ]))
  hash.labelled s bytes1

end chain_hash
