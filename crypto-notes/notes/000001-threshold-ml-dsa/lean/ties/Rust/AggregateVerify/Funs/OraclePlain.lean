-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.OraclePlain
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::oracle::plain::first]: loop body 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.oracle.plain.first_loop.body
  {N : Std.Usize} (d : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 N))
    (Array Std.U64 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize d i
    let a ← Array.update out i i1
    ok (cont (iter1, a))

/-- [aggregate_verify::oracle::plain::first]: loop 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_verify.oracle.plain.first_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (d : Array Std.U64 8#usize) (out : Array Std.U64 N) :
  Result (Array Std.U64 N)
  := do
  loop
    (fun (iter1, out1) => oracle.plain.first_loop.body d iter1 out1)
    (iter, out)

/-- [aggregate_verify::oracle::plain::first]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.first
  (N : Std.Usize) (d : Array Std.U64 8#usize) : Result (Array Std.U64 N) := do
  let out := Array.repeat N 0#u64
  oracle.plain.first_loop { start := 0#usize, «end» := N } d out

/-- [aggregate_verify::oracle::plain::counted]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.counted
  (words : Std.Usize) (number : Std.U16) (byte : Std.U8) : Result Std.U64 := do
  massert (words <= 4294967295#usize)
  let i ← lift (UScalar.cast .U64 words)
  let i1 ← lift (core.convert.num.FromU64U16.from number)
  let i2 ← i1 <<< 32#i32
  let i3 ← lift (i ||| i2)
  let i4 ← lift (core.convert.num.FromU64U8.from byte)
  let i5 ← i4 <<< 48#i32
  ok (i3 ||| i5)

/-- [aggregate_verify::oracle::plain::hashed]: loop body 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.oracle.plain.hashed_loop.body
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

/-- [aggregate_verify::oracle::plain::hashed]: loop 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_verify.oracle.plain.hashed_loop
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.U8 64#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => oracle.plain.hashed_loop.body d iter1 out1)
    (iter, out)

/-- [aggregate_verify::oracle::plain::hashed]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.hashed
  (input : Slice Std.U8) : Result (Array Std.U64 8#usize) := do
  let d ← ext.sha512 input
  let out := Array.repeat 8#usize 0#u64
  oracle.plain.hashed_loop { start := 0#usize, «end» := 8#usize } d out

/-- [aggregate_verify::oracle::plain::put]: loop body 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.oracle.plain.put_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some i =>
    let i1 ← Slice.index_usize words i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
    ok (cont (iter1, input1))

/-- [aggregate_verify::oracle::plain::put]: loop 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_verify.oracle.plain.put_loop
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8)
  (words : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => oracle.plain.put_loop.body words iter1 input1)
    (iter, input)

/-- [aggregate_verify::oracle::plain::put]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.put
  (input : alloc.vec.Vec Std.U8) (words : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len words
  oracle.plain.put_loop { start := 0#usize, «end» := i } input words

/-- [aggregate_verify::oracle::plain::begun]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.begun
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

/-- [aggregate_verify::oracle::plain::call]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.call
  (label : Slice Std.U8) (key : Array Std.U64 8#usize) (head : Std.U64)
  (body : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  let input ← oracle.plain.begun label key head
  let input1 ← oracle.plain.put input body
  let s := alloc.vec.Vec.deref input1
  oracle.plain.hashed s

/-- [aggregate_verify::oracle::plain::NO_KEY]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.oracle.plain.NO_KEY : Array Std.U64 8#usize := Array.repeat 8#usize 0#u64

/-- [aggregate_verify::oracle::plain::SALT]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.oracle.plain.SALT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 115#u8, 97#u8, 108#u8, 116#u8
      ])

/-- [aggregate_verify::oracle::plain::list_salt]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.list_salt
  (version : Std.U8) (trs : Slice Std.U64) :
  Result (Array Std.U64 7#usize)
  := do
  let i := Slice.len trs
  let i1 ← oracle.plain.counted i 0#u16 version
  let a ← oracle.plain.call oracle.plain.SALT oracle.plain.NO_KEY i1 trs
  oracle.plain.first 7#usize a

/-- [aggregate_verify::oracle::plain::ID]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.oracle.plain.ID : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 105#u8, 100#u8
      ])

/-- [aggregate_verify::oracle::plain::list_id]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.list_id
  (words : Slice Std.U64) : Result (Array Std.U64 8#usize) := do
  let i := Slice.len words
  let i1 ← lift (UScalar.cast .U64 i)
  oracle.plain.call oracle.plain.ID oracle.plain.NO_KEY i1 words

/-- [aggregate_verify::oracle::plain::output]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.output
  (last : Slice Std.U8) (j : Std.U32) : Result (Array Std.U64 8#usize) := do
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 last
  let a ← lift (core.num.U32.to_le_bytes j)
  let s ← lift (Array.to_slice a)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let s1 := alloc.vec.Vec.deref input1
  oracle.plain.hashed s1

/-- [aggregate_verify::oracle::plain::zero_words]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.zero_words (m : Std.Usize) : Result Std.Usize := do
  let i ← m % 16#usize
  let i1 ← 9#usize + i
  let i2 ← i1 % 16#usize
  match i2.val with
  | 14 => ok 3#usize
  | 15 => ok 2#usize
  | 0 => ok 1#usize
  | _ => ok 0#usize

/-- [aggregate_verify::oracle::plain::ROUND]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.oracle.plain.ROUND : Slice Std.U8 :=
  Array.to_slice
    (Array.make 21#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 111#u8, 117#u8, 116#u8, 101#u8, 114#u8, 45#u8, 114#u8, 111#u8,
      117#u8, 110#u8, 100#u8
      ])

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::end_round]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.end_round
  (self : oracle.plain.Chain) : Result oracle.plain.Chain := do
  let m := alloc.vec.Vec.len self.open
  let i ← oracle.plain.counted m self.round self.class
  let input ← oracle.plain.begun oracle.plain.ROUND self.key i
  let s ← lift (Array.to_slice self.cv)
  let input1 ← oracle.plain.put input s
  let a := Array.repeat 3#usize 0#u64
  let i1 ← oracle.plain.zero_words m
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a { «end» := i1 }
  let input2 ← oracle.plain.put input1 s1
  let s2 := alloc.vec.Vec.deref self.open
  let input3 ← oracle.plain.put input2 s2
  let s3 := alloc.vec.Vec.deref input3
  let a1 ← oracle.plain.output s3 0#u32
  let i2 ← self.round + 1#u16
  ok
    {
      self
        with
        round := i2,
        cv := a1,
        «open» := (alloc.vec.Vec.new Std.U64),
        last := input3,
        block := 0#u32,
        read := 8#usize,
        fresh := false
    }

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::squeeze]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.squeeze
  (self : oracle.plain.Chain) : Result (Std.U64 × oracle.plain.Chain) := do
  let self1 ← if self.fresh
              then oracle.plain.Chain.end_round self
              else ok self
  let (a, i, i1) ←
    if self1.read = 8#usize
    then
      do
      let i2 ← self1.block + 1#u32
      let s := alloc.vec.Vec.deref self1.last
      let a1 ← oracle.plain.output s i2
      ok (a1, i2, 0#usize)
    else ok (self1.out, self1.block, self1.read)
  let i2 ← i1 + 1#usize
  let i3 ← i2 - 1#usize
  let i4 ← Array.index_usize a i3
  ok (i4, { self1 with out := a, block := i, read := i2 })

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::absorb]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.absorb
  (self : oracle.plain.Chain) (w : Std.U64) : Result oracle.plain.Chain := do
  let v ← alloc.vec.Vec.push self.open w
  ok { self with «open» := v, fresh := true }

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::absorb_words]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.absorb_words
  (self : oracle.plain.Chain) (words : Slice Std.U64) :
  Result oracle.plain.Chain
  := do
  let b ← core.slice.Slice.is_empty words
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 self.open words
  ok { self with «open» := v, fresh := (self.fresh || (¬ b)) }

/-- [aggregate_verify::oracle::plain::KEY]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.oracle.plain.KEY : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 111#u8, 117#u8, 116#u8, 101#u8, 114#u8, 45#u8, 107#u8, 101#u8,
      121#u8
      ])

/-- [aggregate_verify::oracle::plain::statement_key]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.statement_key
  («class» : Std.U8) (words : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  let i := Slice.len words
  let i1 ← oracle.plain.counted i 0#u16 «class»
  oracle.plain.call oracle.plain.KEY oracle.plain.NO_KEY i1 words

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::keyed]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.keyed
  (key : Array Std.U64 8#usize) («class» : Std.U8) :
  Result oracle.plain.Chain
  := do
  let a := Array.repeat 8#usize 0#u64
  let a1 := Array.repeat 8#usize 0#u64
  ok
    {
      key,
      «class»,
      round := 0#u16,
      cv := a,
      «open» := (alloc.vec.Vec.new Std.U64),
      last := (alloc.vec.Vec.new Std.U8),
      out := a1,
      block := 0#u32,
      read := 0#usize,
      fresh := true
    }

/-- [aggregate_verify::oracle::plain::TREE]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.oracle.plain.TREE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 111#u8, 117#u8, 116#u8, 101#u8, 114#u8, 45#u8, 116#u8, 114#u8,
      101#u8, 101#u8
      ])

/-- [aggregate_verify::oracle::plain::tree_call]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.tree_call
  (key : Array Std.U64 8#usize) (head : Std.U64) (body : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  oracle.plain.call oracle.plain.TREE key head body

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::placed_as]: loop body 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.oracle.plain.Chain.placed_as_loop.body
  {N : Std.Usize} (self : oracle.plain.Chain) (tree : Std.U8) (height : Std.U8)
  (words : Std.Usize) (index : Slice Std.U64) (rows : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 N)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 N))) (alloc.vec.Vec (Array Std.U64 N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize index j
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let i3 ← lift (core.convert.num.FromU64U8.from height)
    let i4 ← i3 <<< 32#i32
    let i5 ← lift (i2 ||| i4)
    let i6 ← lift (core.convert.num.FromU64U8.from tree)
    let i7 ← i6 <<< 40#i32
    let i8 ← lift (i5 ||| i7)
    let i9 ← lift (UScalar.cast .U64 words)
    let i10 ← i9 <<< 48#i32
    let head ← lift (i8 ||| i10)
    let i11 ← j * words
    let i12 ← j * words
    let i13 ← i12 + words
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) rows { start := i11, «end» := i13 }
    let a ← oracle.plain.tree_call self.key head s
    let a1 ← oracle.plain.first N a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::placed_as]: loop 0:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
@[rust_loop]
def _root_.aggregate_verify.oracle.plain.Chain.placed_as_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : oracle.plain.Chain) (tree : Std.U8) (height : Std.U8)
  (words : Std.Usize) (index : Slice Std.U64) (rows : Slice Std.U64)
  (out : alloc.vec.Vec (Array Std.U64 N)) :
  Result (alloc.vec.Vec (Array Std.U64 N))
  := do
  loop
    (fun (iter1, out1) => oracle.plain.Chain.placed_as_loop.body self tree
      height words index rows iter1 out1)
    (iter, out)

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::placed_as]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.placed_as
  (N : Std.Usize) (self : oracle.plain.Chain) (p : (Std.U8 × Std.U8))
  (words : Std.Usize) (index : Slice Std.U64) (rows : Slice Std.U64) :
  Result (alloc.vec.Vec (Array Std.U64 N))
  := do
  let (tree, height) := p
  let i ← 1#usize <<< 16#i32
  massert (words < i)
  let i1 := Slice.len index
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 N) i1
  let i2 := Slice.len index
  oracle.plain.Chain.placed_as_loop { start := 0#usize, «end» := i2 } self tree
    height words index rows out

/-- [aggregate_verify::oracle::plain::{aggregate_verify::oracle::plain::Chain}::placed]:
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
def _root_.aggregate_verify.oracle.plain.Chain.placed
  (self : oracle.plain.Chain) («at» : (Std.U8 × Std.U8)) (words : Std.Usize)
  (index : Slice Std.U64) (rows : Slice Std.U64) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  oracle.plain.Chain.placed_as 4#usize self «at» words index rows

end aggregate_verify
