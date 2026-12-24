-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::oracle::plain::put]: loop body 0:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.oracle.plain.put_loop.body
  (words1 : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some i =>
    let i1 ← Slice.index_usize words1 i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
    ok (cont (iter1, input1))

/-- [aggregate_flat_verify_203::oracle::plain::put]: loop 0:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.oracle.plain.put_loop
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8)
  (words1 : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => oracle.plain.put_loop.body words1 iter1 input1)
    (iter, input)

/-- [aggregate_flat_verify_203::oracle::plain::put]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.put
  (input : alloc.vec.Vec Std.U8) (words1 : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len words1
  oracle.plain.put_loop { start := 0#usize, «end» := i } input words1

/-- [aggregate_flat_verify_203::oracle::plain::begun]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.begun
  (label : Slice Std.U8) (key : Array Std.U64 8#usize) (head : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let input ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) label
  let input1 ← alloc.vec.Vec.resize core.clone.CloneU8 input 64#usize 0#u8
  let s ← lift (Array.to_slice key)
  let input2 ← oracle.plain.put input1 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ head ]))
  oracle.plain.put input2 s1

/-- [aggregate_flat_verify_203::oracle::plain::hashed]: loop body 0:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.oracle.plain.hashed_loop.body
  (d : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let «at» ← 8#usize * i
    let i1 ← Array.index_usize d «at»
    let i2 ← «at» + 1#usize
    let i3 ← Array.index_usize d i2
    let i4 ← «at» + 2#usize
    let i5 ← Array.index_usize d i4
    let i6 ← «at» + 3#usize
    let i7 ← Array.index_usize d i6
    let i8 ← «at» + 4#usize
    let i9 ← Array.index_usize d i8
    let i10 ← «at» + 5#usize
    let i11 ← Array.index_usize d i10
    let i12 ← «at» + 6#usize
    let i13 ← Array.index_usize d i12
    let i14 ← «at» + 7#usize
    let i15 ← Array.index_usize d i14
    let i16 ←
      lift (core.num.U64.from_le_bytes
        (Array.make 8#usize [ i1, i3, i5, i7, i9, i11, i13, i15 ]))
    let a ← Array.update out i i16
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_203::oracle::plain::hashed]: loop 0:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.oracle.plain.hashed_loop
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.U8 64#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => oracle.plain.hashed_loop.body d iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::oracle::plain::hashed]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.hashed
  (input : Slice Std.U8) : Result (Array Std.U64 8#usize) := do
  let d ← ext.sha512 input
  let out := Array.repeat 8#usize 0#u64
  oracle.plain.hashed_loop { start := 0#usize, «end» := 8#usize } d out

/-- [aggregate_flat_verify_203::oracle::plain::call]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.call
  (label : Slice Std.U8) (key : Array Std.U64 8#usize) (head : Std.U64)
  (body : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  let input ← oracle.plain.begun label key head
  let input1 ← oracle.plain.put input body
  let s := alloc.vec.Vec.deref input1
  oracle.plain.hashed s

/-- [aggregate_flat_verify_203::oracle::plain::NO_KEY]
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.oracle.plain.NO_KEY : Array Std.U64 8#usize := Array.repeat 8#usize 0#u64

/-- [aggregate_flat_verify_203::oracle::plain::PAIR]
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.oracle.plain.PAIR : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 112#u8, 97#u8, 105#u8,
      114#u8
      ])

/-- [aggregate_flat_verify_203::oracle::plain::pair_block]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.pair_block
  (address : Std.U64) (j : Std.Usize) : Result (Array Std.U64 8#usize) := do
  let i ← lift (UScalar.cast .U64 j)
  let i1 ← 1#u64 <<< 32#i32
  let i2 ← lift (i ||| i1)
  let s ← lift (Array.to_slice (Array.make 1#usize [ address ]))
  oracle.plain.call oracle.plain.PAIR oracle.plain.NO_KEY i2 s

/-- [aggregate_flat_verify_203::matrix::WORDS]
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.matrix.WORDS : Std.Usize := 5474#usize

/-- [aggregate_flat_verify_203::oracle::plain::pair_stream]: loop body 0:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.oracle.plain.pair_stream_loop.body
  (address : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words1)
  | some j =>
    let a ← oracle.plain.pair_block address j
    let s ← lift (Array.to_slice a)
    let words2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words1 s
    ok (cont (iter1, words2))

/-- [aggregate_flat_verify_203::oracle::plain::pair_stream]: loop 0:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.oracle.plain.pair_stream_loop
  (iter : core.ops.range.Range Std.Usize) (address : Std.U64)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words2) => oracle.plain.pair_stream_loop.body address iter1
      words2)
    (iter, words1)

/-- [aggregate_flat_verify_203::oracle::plain::pair_stream]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.pair_stream
  (address : Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← matrix.WORDS / 8#usize
  let i1 ← i + 1#usize
  let words1 ←
    oracle.plain.pair_stream_loop { start := 0#usize, «end» := i1 } address
      (alloc.vec.Vec.new Std.U64)
  alloc.vec.Vec.truncate Global words1 matrix.WORDS

/-- [aggregate_flat_verify_203::oracle::plain::KEYS]
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.oracle.plain.KEYS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 107#u8, 101#u8, 121#u8,
      115#u8
      ])

/-- [aggregate_flat_verify_203::oracle::plain::key_digest]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.key_digest
  («name» : Array Std.U64 8#usize) (list : Slice (Array Std.U8 1952#usize)) :
  Result (Array Std.U64 8#usize)
  := do
  let i := Slice.len list
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← mldsa.KEY_BYTES / 8#usize
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← i1 * i3
  let input ← oracle.plain.begun oracle.plain.KEYS «name» i4
  let s ← core.slice.SliceArray.as_flattened list
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let s1 := alloc.vec.Vec.deref input1
  oracle.plain.hashed s1

/-- [aggregate_flat_verify_203::oracle::plain::NAME]
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.oracle.plain.NAME : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 110#u8, 97#u8, 109#u8,
      101#u8
      ])

/-- [aggregate_flat_verify_203::oracle::plain::list_name]:
    Source: 'aggregate/flat-verify/src/oracle/plain.rs' -/
def _root_.aggregate_flat_verify_203.oracle.plain.list_name
  (trs : Slice Std.U64) : Result (Array Std.U64 8#usize) := do
  let i := Slice.len trs
  let i1 ← lift (UScalar.cast .U64 i)
  oracle.plain.call oracle.plain.NAME oracle.plain.NO_KEY i1 trs

end aggregate_flat_verify_203
