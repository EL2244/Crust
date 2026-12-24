-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.OraclePlain
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::{aggregate_flat_verify_registered::oracle::plain::keyed::Chain}::absorb_words]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.Chain.absorb_words
  (self : oracle.plain.keyed.Chain) (words1 : Slice Std.U64) :
  Result oracle.plain.keyed.Chain
  := do
  let b ← core.slice.Slice.is_empty words1
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 self.open words1
  ok { self with «open» := v, fresh := (self.fresh || (¬ b)) }

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::output]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.output
  (last : Slice Std.U8) (j : Std.U32) : Result (Array Std.U64 8#usize) := do
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 last
  let a ← lift (core.num.U32.to_le_bytes j)
  let s ← lift (Array.to_slice a)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let s1 := alloc.vec.Vec.deref input1
  oracle.plain.hashed s1

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::zero_words]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.zero_words (m : Std.Usize) : Result Std.Usize := do
  let i ← m % 16#usize
  let i1 ← 9#usize + i
  let i2 ← i1 % 16#usize
  match i2.val with
  | 14 => ok 3#usize
  | 15 => ok 2#usize
  | 0 => ok 1#usize
  | _ => ok 0#usize

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::counted]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.counted
  (words1 : Std.Usize) (number : Std.U16) (byte : Std.U8) :
  Result Std.U64
  := do
  massert (words1 <= 4294967295#usize)
  let i ← lift (UScalar.cast .U64 words1)
  let i1 ← lift (core.convert.num.FromU64U16.from number)
  let i2 ← i1 <<< 32#i32
  let i3 ← lift (i ||| i2)
  let i4 ← lift (core.convert.num.FromU64U8.from byte)
  let i5 ← i4 <<< 48#i32
  ok (i3 ||| i5)

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::labels::ROUND]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.labels.ROUND : Slice Std.U8 :=
  Array.to_slice
    (Array.make 24#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 49#u8, 52#u8, 50#u8, 45#u8,
      114#u8, 111#u8, 117#u8, 110#u8, 100#u8
      ])

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::{aggregate_flat_verify_registered::oracle::plain::keyed::Chain}::end_round]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.Chain.end_round
  (self : oracle.plain.keyed.Chain) : Result oracle.plain.keyed.Chain := do
  let m := alloc.vec.Vec.len self.open
  let i ← oracle.plain.keyed.counted m self.round self.class
  let input ← oracle.plain.begun oracle.plain.keyed.labels.ROUND self.key i
  let s ← lift (Array.to_slice self.cv)
  let input1 ← oracle.plain.put input s
  let a := Array.repeat 3#usize 0#u64
  let i1 ← oracle.plain.keyed.zero_words m
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a { «end» := i1 }
  let input2 ← oracle.plain.put input1 s1
  let s2 := alloc.vec.Vec.deref self.open
  let input3 ← oracle.plain.put input2 s2
  let s3 := alloc.vec.Vec.deref input3
  let a1 ← oracle.plain.keyed.output s3 0#u32
  let i2 ← lift (core.num.U16.wrapping_add self.round 1#u16)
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

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::{aggregate_flat_verify_registered::oracle::plain::keyed::Chain}::squeeze]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.Chain.squeeze
  (self : oracle.plain.keyed.Chain) :
  Result (Std.U64 × oracle.plain.keyed.Chain)
  := do
  let self1 ←
    if self.fresh
    then oracle.plain.keyed.Chain.end_round self
    else ok self
  let (a, i, i1) ←
    if self1.read = 8#usize
    then
      do
      let i2 ← self1.block + 1#u32
      let s := alloc.vec.Vec.deref self1.last
      let a1 ← oracle.plain.keyed.output s i2
      ok (a1, i2, 0#usize)
    else ok (self1.out, self1.block, self1.read)
  let i2 ← i1 + 1#usize
  let i3 ← i2 - 1#usize
  let i4 ← Array.index_usize a i3
  ok (i4, { self1 with out := a, block := i, read := i2 })

/-- [aggregate_flat_verify_registered::transcript::whole::DIGEST]
    Source: 'aggregate/flat-verify/src/transcript/whole.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.transcript.whole.DIGEST : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::labels::LIST]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.labels.LIST : Slice Std.U8 :=
  Array.to_slice
    (Array.make 23#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 49#u8, 52#u8, 50#u8, 45#u8,
      108#u8, 105#u8, 115#u8, 116#u8
      ])

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::labels::TREE]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.labels.TREE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 23#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 49#u8, 52#u8, 50#u8, 45#u8,
      116#u8, 114#u8, 101#u8, 101#u8
      ])

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::tree_call]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.tree_call
  (start : oracle.plain.keyed.Start) (head : Std.U64) (body : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  if start.list
  then oracle.plain.call oracle.plain.keyed.labels.LIST start.key head body
  else oracle.plain.call oracle.plain.keyed.labels.TREE start.key head body

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::first]: loop body 0:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.first_loop.body
  (d : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize d i
    let a ← Array.update out i i1
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::first]: loop 0:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.first_loop
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.U64 8#usize)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => oracle.plain.keyed.first_loop.body d iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::first]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.first
  (d : Array Std.U64 8#usize) : Result (Array Std.U64 4#usize) := do
  let out := Array.repeat 4#usize 0#u64
  oracle.plain.keyed.first_loop
    { start := 0#usize, «end» := transcript.whole.DIGEST } d out

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::tree_calls]: loop body 0:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.tree_calls_loop.body
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8) (height : Std.U8)
  («at» : Slice Std.U32) (words1 : Slice Std.U64) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize «at» j
    let i1 ← lift (core.convert.num.FromU64U32.from i)
    let i2 ← lift (core.convert.num.FromU64U8.from height)
    let i3 ← i2 <<< 32#i32
    let i4 ← lift (i1 ||| i3)
    let i5 ← lift (core.convert.num.FromU64U8.from tree1)
    let i6 ← i5 <<< 40#i32
    let i7 ← lift (i4 ||| i6)
    let i8 ← lift (UScalar.cast .U64 width)
    let i9 ← i8 <<< 48#i32
    let head ← lift (i7 ||| i9)
    let i10 ← j * width
    let i11 ← j * width
    let i12 ← i11 + width
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) words1 { start := i10, «end» := i12 }
    let a ← oracle.plain.keyed.tree_call start head s
    let a1 ← oracle.plain.keyed.first a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::tree_calls]: loop 0:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.tree_calls_loop
  (iter : core.ops.range.Range Std.Usize) (start : oracle.plain.keyed.Start)
  (tree1 : Std.U8) (height : Std.U8) («at» : Slice Std.U32)
  (words1 : Slice Std.U64) (width : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, out1) => oracle.plain.keyed.tree_calls_loop.body start tree1
      height «at» words1 width iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::tree_calls]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.tree_calls
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8) (height : Std.U8)
  («at» : Slice Std.U32) (words1 : Slice Std.U64) (width : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let i ← 1#usize <<< 16#i32
  massert (width < i)
  let i1 := Slice.len «at»
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 4#usize) i1
  let i2 := Slice.len «at»
  oracle.plain.keyed.tree_calls_loop { start := 0#usize, «end» := i2 } start
    tree1 height «at» words1 width out

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::{aggregate_flat_verify_registered::oracle::plain::keyed::Chain}::tree_start]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.Chain.tree_start
  (self : oracle.plain.keyed.Chain) : Result oracle.plain.keyed.Start := do
  ok { list := false, key := self.key }

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::labels::KEY]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.labels.KEY : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 49#u8, 52#u8, 50#u8, 45#u8,
      107#u8, 101#u8, 121#u8
      ])

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::ID]
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.ID : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 102#u8, 108#u8, 97#u8, 116#u8, 45#u8, 105#u8, 100#u8
      ])

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::flat_id]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.flat_id
  (words1 : Slice Std.U64) : Result (Array Std.U64 8#usize) := do
  let i := Slice.len words1
  let i1 ← lift (UScalar.cast .U64 i)
  oracle.plain.call oracle.plain.keyed.ID oracle.plain.NO_KEY i1 words1

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::statement_key]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.statement_key
  («class» : Std.U8) (words1 : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  let i := Slice.len words1
  let i1 ← oracle.plain.keyed.counted i 0#u16 «class»
  oracle.plain.call oracle.plain.keyed.labels.KEY oracle.plain.NO_KEY i1 words1

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::list_start]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.list_start
  («name» : Array Std.U64 8#usize) : Result oracle.plain.keyed.Start := do
  ok { list := true, key := «name» }

/-- [aggregate_flat_verify_registered::oracle::plain::keyed::{aggregate_flat_verify_registered::oracle::plain::keyed::Chain}::keyed]:
    Source: 'aggregate/flat-verify/src/oracle/plain/keyed.rs' -/
def _root_.aggregate_flat_verify_registered.oracle.plain.keyed.Chain.keyed
  (key : Array Std.U64 8#usize) («class» : Std.U8) :
  Result oracle.plain.keyed.Chain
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

end aggregate_flat_verify_registered
