-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoardHash.Types
import Rust.ChainBoardHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared_hash

variable [X : Ext]

/-- [varve::hash::start]:
    Source: '../code/varve/src/hash.rs' -/
def _root_.chain_prepared_hash.varve.hash.start
  (label : Slice Std.U8) (first : Slice Std.U8) : Result mldsa.keccak.Xof := do
  let x ← mldsa.keccak.Xof.labelled label
  mldsa.keccak.Xof.with x first

/-- [varve::hash::bytes]:
    Source: '../code/varve/src/hash.rs' -/
def _root_.chain_prepared_hash.varve.hash.bytes
  (N : Std.Usize) (h : mldsa.keccak.Xof) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let stream ← mldsa.keccak.Xof.finish h
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← mldsa.keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [chain_prepared::hash::head]:
    Source: 'prepared/src/hash.rs' -/
def _root_.chain_prepared_hash.hash.head (signed : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 112#u8,
        114#u8, 101#u8, 112#u8, 97#u8, 114#u8, 101#u8, 100#u8, 47#u8, 104#u8,
        101#u8, 97#u8, 100#u8
        ]))
  let x ← varve.hash.start s signed
  varve.hash.bytes 48#usize x

/-- [chain_prepared::hash::bundle]:
    Source: 'prepared/src/hash.rs' -/
def _root_.chain_prepared_hash.hash.bundle (bundle : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 112#u8,
        114#u8, 101#u8, 112#u8, 97#u8, 114#u8, 101#u8, 100#u8, 47#u8, 98#u8,
        117#u8, 110#u8, 100#u8, 108#u8, 101#u8
        ]))
  let x ← varve.hash.start s bundle
  varve.hash.bytes 48#usize x

/-- [chain_prepared::hash::signing]:
    Source: 'prepared/src/hash.rs' -/
def _root_.chain_prepared_hash.hash.signing
  (seed : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 112#u8,
        114#u8, 101#u8, 112#u8, 97#u8, 114#u8, 101#u8, 100#u8, 47#u8, 115#u8,
        105#u8, 103#u8, 110#u8, 105#u8, 110#u8, 103#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let x ← varve.hash.start s s1
  varve.hash.bytes 32#usize x

/-- [chain_prepared::hash::secret]:
    Source: 'prepared/src/hash.rs' -/
def _root_.chain_prepared_hash.hash.secret
  (seed : Array Std.U8 32#usize) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 112#u8,
        114#u8, 101#u8, 112#u8, 97#u8, 114#u8, 101#u8, 100#u8, 47#u8, 115#u8,
        101#u8, 99#u8, 114#u8, 101#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let x ← varve.hash.start s s1
  varve.hash.bytes 64#usize x

end chain_prepared_hash
