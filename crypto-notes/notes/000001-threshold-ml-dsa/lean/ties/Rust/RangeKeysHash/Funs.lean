-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeysHash.Types
import Rust.RangeKeysHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys_hash

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.range_keys_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.range_keys_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [range_keys::hash::g_values]: loop body 1:
    Source: 'range-keys/src/hash.rs' -/
@[rust_loop_body]
def _root_.range_keys_hash.hash.g_values_loop0_loop0.body
  (n : Std.Usize) (block : Array Std.U8 408#usize)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let i ← 3#usize * j
    let i1 ← Array.index_usize block i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * j
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize block i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let i8 ← lift (i2 ||| i7)
    let i9 ← 3#usize * j
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize block i10
    let i12 ← lift (UScalar.cast .U32 i11)
    let i13 ← lift (i12 &&& 127#u32)
    let i14 ← i13 <<< 16#i32
    let x ← lift (i8 ||| i14)
    let b ← ct.open core.core.marker.CopyBool (x < mldsa.ring.Q)
    if b
    then
      let i15 := alloc.vec.Vec.len values
      if i15 < n
      then let values1 ← alloc.vec.Vec.push values x
           ok (cont (iter1, values1))
      else ok (cont (iter1, values))
    else ok (cont (iter1, values))

/-- [range_keys::hash::g_values]: loop 1:
    Source: 'range-keys/src/hash.rs' -/
@[rust_loop]
def _root_.range_keys_hash.hash.g_values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (values : alloc.vec.Vec Std.U32) (block : Array Std.U8 408#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => hash.g_values_loop0_loop0.body n block iter1
      values1)
    (iter, values)

/-- [range_keys::hash::g_values]: loop body 0:
    Source: 'range-keys/src/hash.rs' -/
@[rust_loop_body]
def _root_.range_keys_hash.hash.g_values_loop0.body
  (n : Std.Usize) (stream : mldsa.keccak.Stream)
  (values : alloc.vec.Vec Std.U32) (block : Array Std.U8 408#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.U32) × (Array
    Std.U8 408#usize)) ((alloc.vec.Vec Std.U32) × (Array Std.U8 408#usize)))
  := do
  let i := alloc.vec.Vec.len values
  if i < n
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut block)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let block1 := to_slice_mut_back s1
    let values1 ←
      hash.g_values_loop0_loop0 { start := 0#usize, «end» := 136#usize } n
        values block1
    ok (cont (stream1, values1, block1))
  else ok (done (values, block))

/-- [range_keys::hash::g_values]: loop 0:
    Source: 'range-keys/src/hash.rs' -/
@[rust_loop]
def _root_.range_keys_hash.hash.g_values_loop0
  (n : Std.Usize) (stream : mldsa.keccak.Stream)
  (values : alloc.vec.Vec Std.U32) (block : Array Std.U8 408#usize) :
  Result ((alloc.vec.Vec Std.U32) × (Array Std.U8 408#usize))
  := do
  loop
    (fun (stream1, values1, block1) => hash.g_values_loop0.body n stream1
      values1 block1)
    (stream, values, block)

/-- [range_keys::hash::g_values]:
    Source: 'range-keys/src/hash.rs' -/
def _root_.range_keys_hash.hash.g_values
  (label1 : Slice Std.U8) (input : Slice Std.U8) (head : Std.Usize)
  (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  := do
  let x ← mldsa.keccak.Xof.labelled label1
  let x1 ← mldsa.keccak.Xof.with x input
  let stream ← mldsa.keccak.Xof.finish x1
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 head
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let values := alloc.vec.Vec.with_capacity Std.U32 n
  let block := Array.repeat 408#usize 0#u8
  let bytes1 := deref_mut_back s1
  let (values1, block1) ← hash.g_values_loop0 n stream1 values block
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) block1
  ok (bytes1, values1)

end range_keys_hash
