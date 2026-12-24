-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedFixed.Types
import Rust.RimeEarnedFixed.Funs.FixedSetDescribe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::view]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.view
  (self : fixed_set.transcript.Transcript) :
  Result (Array Std.U8 64#usize)
  := do
  let i := alloc.vec.Vec.len self.views
  let i1 ← i - 1#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    64#usize)) self.views i1

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::deal_digest]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.deal_digest
  (self : fixed_set.transcript.Transcript) (i : Std.U16) (j : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let f ← frame.hr self.d.row.set s
  let s1 ← lift (Array.to_slice self.d.pid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.word f2 j
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let f4 ← frame.Framed.part f3 s2
  frame.Framed.public 64#usize f4

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::coin_digest]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.coin_digest
  (self : fixed_set.transcript.Transcript) (j : Std.U16) (coin : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let f ← frame.hr self.d.row.set s
  let s1 ← lift (Array.to_slice self.d.pid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.part f2 coin
  frame.Framed.public 64#usize f3

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::fixed]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.fixed_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v a
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::fixed]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.fixed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.fixed_loop.body v
      iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::fixed]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.fixed
  (self : fixed_set.transcript.Transcript) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.d.pid)
  let s1 ← lift (Array.to_slice self.rho)
  let v ← pack.join s s1
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice self.sid)
  let out ← pack.join s2 s3
  let i := alloc.vec.Vec.len self.views
  fixed_set.transcript.Transcript.fixed_loop { start := 0#usize, «end» := i }
    self.views out

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::new]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.new
  (d : fixed_set.describe.Description) :
  Result fixed_set.transcript.Transcript
  := do
  let views ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U8 64#usize)) d.pid
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  ok
    {
      d,
      round := 1#u16,
      views,
      entries :=
        (alloc.vec.Vec.new (alloc.vec.Vec fixed_set.transcript.Listed)),
      rho := a,
      sid := a1,
      «public» := (alloc.vec.Vec.new Std.U8)
    }

/-- [rime_earned::fixed_set::transcript::entry_digest]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.entry_digest
  (entry : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 101#u8, 110#u8, 116#u8, 114#u8, 121#u8 ]))
  let f ← frame.hk s
  let f1 ← frame.Framed.part f entry
  frame.Framed.public 64#usize f1

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::signed]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.signed
  (self : fixed_set.transcript.Transcript) (j : Std.U16) (entry : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
  let f ← frame.hk s
  let a ← fixed_set.transcript.Transcript.view self
  let s1 ← lift (Array.to_slice a)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.round
  let f3 ← frame.Framed.word f2 j
  let a1 ← fixed_set.transcript.entry_digest entry
  let s2 ← lift (Array.to_slice a1)
  let f4 ← frame.Framed.part f3 s2
  frame.Framed.public 64#usize f4

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::entry]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.entry
  (self : fixed_set.transcript.Transcript) (k : Std.Usize) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i ← k - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      fixed_set.transcript.Listed)) self.entries i
  let i1 ← lift (core.convert.num.FromUsizeU16.from j)
  let i2 ← i1 - 1#usize
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      fixed_set.transcript.Listed) v i2
  ok (alloc.vec.Vec.deref l.entry)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::image_pad]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.image_pad
  (self : fixed_set.transcript.Transcript) (j : Std.U16)
  (opening : Slice Std.U8) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 105#u8, 109#u8, 97#u8, 103#u8, 101#u8
        ]))
  let f ← frame.hr self.d.row.set s
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.views 2#usize
  let s1 ← lift (Array.to_slice a)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.part f2 opening
  let i ← fixed_set.piece.image_len self.d.row
  let i1 ← 64#usize + i
  frame.Framed.stream f3 i1

/-- [rime_earned::fixed_set::transcript::first]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.first
  (failed : Std.U16) (j : Std.U16) (passes : Bool) : Result Std.U16 := do
  if failed = 0#u16
  then if passes
       then ok failed
       else ok j
  else ok failed

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::sig_len]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.sig_len
  (self : fixed_set.transcript.Transcript) : Result Std.Usize := do
  if self.round = 2#u16
  then ok capped.ext.SIGNATURE
  else ok 0#usize

/-- [rime_earned::fixed_set::transcript::ids_len]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.ids_len
  (t : Std.U16) (j : Std.U16) : Result Std.Usize := do
  let i ← t - j
  let i1 ← i + 1#u16
  let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
  64#usize * i2

/-- [rime_earned::fixed_set::transcript::entry_len]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.entry_len
  (row : params.Row) (k : Std.U16) (j : Std.U16) : Result Std.Usize := do
  let t ← lift (UScalar.cast .U16 row.t)
  let i ← t - j
  let above ← lift (core.convert.num.FromUsizeU16.from i)
  match k with
  | 1#uscalar => let i1 ← 64#usize * above
                 96#usize + i1
  | 2#uscalar => capped.ext.KEM + 32#usize
  | 3#uscalar =>
    let i1 ← 64#usize * above
    let i2 ← fixed_set.transcript.ids_len t j
    let i3 ← i1 + i2
    let i4 ← i3 + 64#usize
    let i5 ← fixed_set.piece.image_len row
    i4 + i5
  | _ => ok 48#usize

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::listed_len]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.listed_len
  (self : fixed_set.transcript.Transcript) (j : Std.U16) :
  Result Std.Usize
  := do
  let i ← fixed_set.transcript.entry_len self.d.row self.round j
  let i1 ← fixed_set.transcript.Transcript.sig_len self
  i + i1

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::listed_lens]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.listed_lens_loop.body
  (self : fixed_set.transcript.Transcript)
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← fixed_set.transcript.Transcript.listed_len self j
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::listed_lens]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.listed_lens_loop
  (iter : core.ops.range.Range Std.U16)
  (self : fixed_set.transcript.Transcript) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.listed_lens_loop.body
      self iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::listed_lens]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.transcript.Transcript.listed_lens
  (self : fixed_set.transcript.Transcript) («end» : Std.U16) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  fixed_set.transcript.Transcript.listed_lens_loop { start := 1#u16, «end» }
    self (alloc.vec.Vec.new Std.Usize)

/-- [rime_earned::fixed_set::transcript::parts]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.parts_loop.body
  (b : Slice Std.U8) (lens : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize lens a
    let «end» ← «at» + i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1, «end»))

/-- [rime_earned::fixed_set::transcript::parts]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.parts_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (lens : Slice Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, at1) => fixed_set.transcript.parts_loop.body b lens
      iter1 out1 at1)
    (iter, out, «at»)

/-- [rime_earned::fixed_set::transcript::parts]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.parts
  (b : Slice Std.U8) (lens : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len lens
  fixed_set.transcript.parts_loop { start := 0#usize, «end» := i } b lens
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 0#usize

/-- [rime_earned::fixed_set::transcript::total]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.total_loop.body
  (lens : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let i ← Slice.index_usize lens a
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [rime_earned::fixed_set::transcript::total]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.total_loop
  (iter : core.ops.range.Range Std.Usize) (lens : Slice Std.Usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => fixed_set.transcript.total_loop.body lens iter1 sum1)
    (iter, sum)

/-- [rime_earned::fixed_set::transcript::total]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.total
  (lens : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len lens
  fixed_set.transcript.total_loop { start := 0#usize, «end» := i } lens 0#usize

/-- [rime_earned::fixed_set::transcript::split]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.split
  (b : Slice Std.U8) (lens : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← fixed_set.transcript.total lens
  let i1 := Slice.len b
  if i = i1
  then let v ← fixed_set.transcript.parts b lens
       ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::coins]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.coins_loop.body
  (self : fixed_set.transcript.Transcript)
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let s ← fixed_set.transcript.Transcript.entry self 2#usize j
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
        { start := capped.ext.KEM }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::coins]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.coins_loop
  (iter : core.ops.range.Range Std.U16)
  (self : fixed_set.transcript.Transcript) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.coins_loop.body self
      iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::coins]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.transcript.Transcript.coins
  (self : fixed_set.transcript.Transcript) («end» : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  fixed_set.transcript.Transcript.coins_loop { start := 1#u16, «end» } self
    (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::toss]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.toss
  (self : fixed_set.transcript.Transcript) :
  Result fixed_set.transcript.Transcript
  := do
  let i ← fixed_set.describe.Description.t self.d
  let i1 ← i + 1#u16
  let coins ← fixed_set.transcript.Transcript.coins self i1
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 114#u8, 104#u8, 111#u8
        ]))
  let f ← frame.hr self.d.row.set s
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.views 1#usize
  let s1 ← lift (Array.to_slice a)
  let f1 ← frame.Framed.part f s1
  let s2 := alloc.vec.Vec.deref coins
  let f2 ← frame.Framed.part f1 s2
  let both ← frame.Framed.public 96#usize f2
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut self.rho)
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) both
      { «end» := 32#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let a1 := to_slice_mut_back s5
  let a2 ← rows.matrix_seed self.d.row a1
  let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut self.sid)
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) both
      { start := 32#usize }
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let a3 := to_slice_mut_back1 s8
  ok { self with rho := a2, sid := a3 }

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::ids]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.ids
  (self : fixed_set.transcript.Transcript) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i ← fixed_set.describe.Description.t self.d
  let i1 ← i - j
  let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
  let «at» ← 64#usize * i2
  let s ← fixed_set.transcript.Transcript.entry self 3#usize j
  let i3 ← fixed_set.describe.Description.t self.d
  let i4 ← fixed_set.transcript.ids_len i3 j
  let i5 ← «at» + i4
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s { start := «at», «end» := i5 }

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::put_ids]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.put_ids_loop.body
  (self : fixed_set.transcript.Transcript)
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let s ← fixed_set.transcript.Transcript.ids self j
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::put_ids]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.put_ids_loop
  (iter : core.ops.range.Range Std.U16)
  (self : fixed_set.transcript.Transcript) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.put_ids_loop.body
      self iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::put_ids]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.transcript.Transcript.put_ids
  (self : fixed_set.transcript.Transcript) («end» : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  fixed_set.transcript.Transcript.put_ids_loop { start := 1#u16, «end» } self
    out

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::publish]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.publish_loop.body
  (strings : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i := Slice.len strings
    let i1 ← i - 1#usize
    let i2 ← i1 - a
    let v ← Slice.index_usize strings i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 64#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::publish]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.publish_loop
  (iter : core.ops.range.Range Std.Usize)
  (strings : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.publish_loop.body
      strings iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::publish]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.publish
  (self : fixed_set.transcript.Transcript)
  (strings : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.rho)
  let s1 ← lift (Array.to_slice self.sid)
  let out ← pack.join s s1
  let i ← fixed_set.describe.Description.t self.d
  let i1 ← i + 1#u16
  let out1 ← fixed_set.transcript.Transcript.put_ids self i1 out
  let i2 := Slice.len strings
  fixed_set.transcript.Transcript.publish_loop
    { start := 0#usize, «end» := i2 } strings out1

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::opened]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.opened
  (self : fixed_set.transcript.Transcript) (j : Std.U16)
  (opening : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let entry ← fixed_set.transcript.Transcript.entry self 3#usize j
  let w ← fixed_set.transcript.Transcript.image_pad self j opening
  let s := alloc.vec.Vec.deref w
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let i := Slice.len entry
  let i1 ← i - 64#usize
  let i2 ← fixed_set.piece.image_len self.d.row
  let i3 ← i1 - i2
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
      { start := i3 }
  let s3 ← capped.wipe.xor s1 s2
  ok (deref_mut_back s3)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::all_opened]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.all_opened_loop.body
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let l ← Slice.index_usize listed a
    let s := alloc.vec.Vec.deref l.entry
    let v ← fixed_set.transcript.Transcript.opened self i1 s
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::all_opened]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.all_opened_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.all_opened_loop.body
      self listed iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::all_opened]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.all_opened
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len listed
  fixed_set.transcript.Transcript.all_opened_loop
    { start := 0#usize, «end» := i } self listed (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8))

/-- [rime_earned::fixed_set::transcript::unpacked]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.unpacked_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← 736#usize * l
    let a ← mldsa.encode.unpack b i 23#u32
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::unpacked]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.unpacked_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.unpacked_loop.body b iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::unpacked]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.unpacked
  (b : Slice Std.U8) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) k
  fixed_set.transcript.unpacked_loop { start := 0#usize, «end» := k } b out

/-- [rime_earned::fixed_set::transcript::narrow]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.narrow
  (string : Slice Std.U8) (k : Std.Usize) : Result Bool := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) string
      { start := 64#usize }
  let v ← fixed_set.transcript.unpacked s k
  let s1 := alloc.vec.Vec.deref v
  mldsa.verify.reduced s1 k

/-- [rime_earned::fixed_set::transcript::too_wide]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.too_wide_loop.body
  (strings : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let v ← Slice.index_usize strings a
    let s := alloc.vec.Vec.deref v
    let b ← fixed_set.transcript.narrow s k
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::transcript::too_wide]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.too_wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (strings : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => fixed_set.transcript.too_wide_loop.body strings k
      iter1 failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::transcript::too_wide]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.too_wide
  (strings : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result Std.U16
  := do
  let i := Slice.len strings
  fixed_set.transcript.too_wide_loop { start := 0#usize, «end» := i } strings k
    0#u16

/-- [rime_earned::fixed_set::transcript::zeros]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.zeros (string : Slice Std.U8) : Result Bool := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) string { «end» := 64#usize }
  let a := Array.repeat 64#usize 0#u8
  let s1 ← lift (Array.to_slice a)
  capped.wipe.same s s1

/-- [rime_earned::fixed_set::transcript::unopened]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.unopened_loop.body
  (strings : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let v ← Slice.index_usize strings a
    let s := alloc.vec.Vec.deref v
    let b ← fixed_set.transcript.zeros s
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::transcript::unopened]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.unopened_loop
  (iter : core.ops.range.Range Std.Usize)
  (strings : Slice (alloc.vec.Vec Std.U8)) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => fixed_set.transcript.unopened_loop.body strings
      iter1 failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::transcript::unopened]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.unopened
  (strings : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len strings
  fixed_set.transcript.unopened_loop { start := 0#usize, «end» := i } strings
    0#u16

/-- [rime_earned::fixed_set::transcript::nobody]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.nobody
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::test_fourth]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.test_fourth
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let strings ← fixed_set.transcript.Transcript.all_opened self listed
  let s := alloc.vec.Vec.deref strings
  let i ← fixed_set.transcript.unopened s
  let r ← fixed_set.transcript.nobody i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref strings
    let i1 ← params.Row.k2 self.d.row
    let i2 ← fixed_set.transcript.too_wide s1 i1
    let r1 ← fixed_set.transcript.nobody i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref strings
      let v ← fixed_set.transcript.Transcript.publish self s2
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::opens_coin]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.opens_coin
  (self : fixed_set.transcript.Transcript) (j : Std.U16) (entry : Slice Std.U8)
  :
  Result Bool
  := do
  let s ← fixed_set.transcript.Transcript.entry self 1#usize j
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) s { start := 32#usize, «end» := 96#usize }
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
      { start := capped.ext.KEM }
  let a ← fixed_set.transcript.Transcript.coin_digest self j s2
  let s3 ← lift (Array.to_slice a)
  capped.wipe.same s1 s3

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::false_coin]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.false_coin_loop.body
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let i2 ← lift (UScalar.cast .U16 a)
    let i3 ← i2 + 1#u16
    let l ← Slice.index_usize listed a
    let s := alloc.vec.Vec.deref l.entry
    let b ← fixed_set.transcript.Transcript.opens_coin self i3 s
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::false_coin]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.false_coin_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) =>
      fixed_set.transcript.Transcript.false_coin_loop.body self listed iter1
      failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::false_coin]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.false_coin
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) :
  Result Std.U16
  := do
  let i := Slice.len listed
  fixed_set.transcript.Transcript.false_coin_loop
    { start := 0#usize, «end» := i } self listed 0#u16

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::is_signed]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.is_signed
  (self : fixed_set.transcript.Transcript) (j : Std.U16)
  (x : fixed_set.transcript.Listed) :
  Result Bool
  := do
  let s ← fixed_set.describe.Description.key self.d j
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
  let s2 := alloc.vec.Vec.deref x.entry
  let a ← fixed_set.transcript.Transcript.signed self j s2
  let s3 ← lift (Array.to_slice a)
  let s4 := alloc.vec.Vec.deref x.sig
  fixed_set.describe.identity_verify s s1 s3 s4

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::unsigned]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.unsigned_loop.body
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let i2 ← lift (UScalar.cast .U16 a)
    let i3 ← i2 + 1#u16
    let l ← Slice.index_usize listed a
    let b ← fixed_set.transcript.Transcript.is_signed self i3 l
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::unsigned]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.unsigned_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => fixed_set.transcript.Transcript.unsigned_loop.body
      self listed iter1 failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::unsigned]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.unsigned
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) :
  Result Std.U16
  := do
  let i := Slice.len listed
  fixed_set.transcript.Transcript.unsigned_loop
    { start := 0#usize, «end» := i } self listed 0#u16

/-- [rime_earned::fixed_set::transcript::invalid_key]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.invalid_key_loop.body
  (listed : Slice fixed_set.transcript.Listed)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let l ← Slice.index_usize listed a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        l.entry { «end» := capped.ext.KEM }
    let b ← capped.ext.kem_valid s
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::transcript::invalid_key]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.invalid_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (listed : Slice fixed_set.transcript.Listed) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => fixed_set.transcript.invalid_key_loop.body listed
      iter1 failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::transcript::invalid_key]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.invalid_key
  (listed : Slice fixed_set.transcript.Listed) : Result Std.U16 := do
  let i := Slice.len listed
  fixed_set.transcript.invalid_key_loop { start := 0#usize, «end» := i } listed
    0#u16

/-- [rime_earned::fixed_set::transcript::require]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.require
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party failed))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::test_second]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.test_second
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← fixed_set.transcript.Transcript.unsigned self listed
  let r ← fixed_set.transcript.nobody i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← fixed_set.transcript.invalid_key listed
    let r1 ← fixed_set.transcript.require i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← fixed_set.transcript.Transcript.false_coin self listed
      fixed_set.transcript.require i2
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::empty_deals]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.empty_deals_loop.body
  (self : fixed_set.transcript.Transcript) (i : Std.U16) (entry : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some j =>
    let i1 ← j - i
    let i2 ← i1 - 1#u16
    let i3 ← lift (core.convert.num.FromUsizeU16.from i2)
    let i4 ← 64#usize * i3
    let «at» ← 96#usize + i4
    let i5 ← «at» + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) entry { start := «at», «end» := i5 }
    let a ← fixed_set.transcript.Transcript.deal_digest self i j
    let s1 ← lift (Array.to_slice a)
    let b ← capped.wipe.same s s1
    ok (cont (iter1, fine && b))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::empty_deals]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.empty_deals_loop
  (iter : core.ops.range.Range Std.U16)
  (self : fixed_set.transcript.Transcript) (i : Std.U16) (entry : Slice Std.U8)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) =>
      fixed_set.transcript.Transcript.empty_deals_loop.body self i entry iter1
      fine1)
    (iter, fine)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::empty_deals]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.empty_deals
  (self : fixed_set.transcript.Transcript) (i : Std.U16) («end» : Std.U16)
  (entry : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← i + 1#u16
  fixed_set.transcript.Transcript.empty_deals_loop { start := i1, «end» } self
    i entry true

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::false_empty]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.false_empty_loop.body
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) («end» : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let i2 ← lift (UScalar.cast .U16 a)
    let i3 ← i2 + 1#u16
    let l ← Slice.index_usize listed a
    let s := alloc.vec.Vec.deref l.entry
    let b ← fixed_set.transcript.Transcript.empty_deals self i3 «end» s
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::false_empty]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.false_empty_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) («end» : Std.U16)
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) =>
      fixed_set.transcript.Transcript.false_empty_loop.body self listed «end»
      iter1 failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::false_empty]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.false_empty
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) («end» : Std.U16) :
  Result Std.U16
  := do
  let i := Slice.len listed
  fixed_set.transcript.Transcript.false_empty_loop
    { start := 0#usize, «end» := i } self listed «end» 0#u16

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::test]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.test
  (self : fixed_set.transcript.Transcript)
  (listed : Slice fixed_set.transcript.Listed) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  match self.round with
  | 1#uscalar =>
    let i ← fixed_set.describe.Description.t self.d
    let i1 ← i + 1#u16
    let i2 ← fixed_set.transcript.Transcript.false_empty self listed i1
    let r ← fixed_set.transcript.nobody i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | 2#uscalar =>
    let r ← fixed_set.transcript.Transcript.test_second self listed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | 3#uscalar => ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
  | _ => fixed_set.transcript.Transcript.test_fourth self listed

/-- [rime_earned::fixed_set::transcript::entry_digests]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.entry_digests_loop.body
  (listed : Slice fixed_set.transcript.Listed)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let l ← Slice.index_usize listed a
    let s := alloc.vec.Vec.deref l.entry
    let a1 ← fixed_set.transcript.entry_digest s
    let s1 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::entry_digests]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.entry_digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (listed : Slice fixed_set.transcript.Listed) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.entry_digests_loop.body listed
      iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::entry_digests]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.entry_digests
  (listed : Slice fixed_set.transcript.Listed) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len listed
  fixed_set.transcript.entry_digests_loop { start := 0#usize, «end» := i }
    listed (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::close]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.close
  (self : fixed_set.transcript.Transcript)
  (listed : alloc.vec.Vec fixed_set.transcript.Listed) :
  Result ((core.result.Result Unit Abort) × fixed_set.transcript.Transcript)
  := do
  let s := alloc.vec.Vec.deref listed
  let r ← fixed_set.transcript.Transcript.test self s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      lift (Array.to_slice
        (Array.make 4#usize [ 118#u8, 105#u8, 101#u8, 119#u8 ]))
    let f ← frame.hk s1
    let a ← fixed_set.transcript.Transcript.view { self with «public» := val }
    let s2 ← lift (Array.to_slice a)
    let f1 ← frame.Framed.part f s2
    let f2 ← frame.Framed.word f1 self.round
    let s3 := alloc.vec.Vec.deref listed
    let v ← fixed_set.transcript.entry_digests s3
    let s4 := alloc.vec.Vec.deref v
    let f3 ← frame.Framed.part f2 s4
    let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let f4 ← frame.Framed.part f3 s5
    let view1 ← frame.Framed.public 64#usize f4
    let v1 ← alloc.vec.Vec.push self.views view1
    let v2 ← alloc.vec.Vec.push self.entries listed
    let self1 ←
      if self.round = 2#u16
      then
        fixed_set.transcript.Transcript.toss
          { self with views := v1, entries := v2, «public» := val }
      else ok { self with views := v1, entries := v2, «public» := val }
    let i ← self1.round + 1#u16
    ok (core.result.Result.Ok (), { self1 with round := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::listed]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.listed
  (self : fixed_set.transcript.Transcript) (x : Slice Std.U8) :
  Result fixed_set.transcript.Listed
  := do
  let i := Slice.len x
  let i1 ← fixed_set.transcript.Transcript.sig_len self
  let «at» ← i - i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) x { «end» := «at» }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
      { start := «at» }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  ok { entry := v, sig := v1 }

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::all_listed]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.Transcript.all_listed_loop.body
  (self : fixed_set.transcript.Transcript)
  (list : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fixed_set.transcript.Listed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fixed_set.transcript.Listed)) (alloc.vec.Vec fixed_set.transcript.Listed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ← Slice.index_usize list a
    let s := alloc.vec.Vec.deref v
    let l ← fixed_set.transcript.Transcript.listed self s
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::all_listed]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.Transcript.all_listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : fixed_set.transcript.Transcript)
  (list : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec fixed_set.transcript.Listed) :
  Result (alloc.vec.Vec fixed_set.transcript.Listed)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.Transcript.all_listed_loop.body
      self list iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::all_listed]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.all_listed
  (self : fixed_set.transcript.Transcript)
  (list : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec fixed_set.transcript.Listed)
  := do
  let i := Slice.len list
  fixed_set.transcript.Transcript.all_listed_loop
    { start := 0#usize, «end» := i } self list (alloc.vec.Vec.new
    fixed_set.transcript.Listed)

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::opens_image]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.opens_image
  (self : fixed_set.transcript.Transcript) (j : Std.U16)
  (opening : Slice Std.U8) :
  Result Bool
  := do
  let string ← fixed_set.transcript.Transcript.opened self j opening
  let s := alloc.vec.Vec.deref string
  let b ← fixed_set.transcript.zeros s
  if b
  then
    let s1 := alloc.vec.Vec.deref string
    let i ← params.Row.k2 self.d.row
    fixed_set.transcript.narrow s1 i
  else ok false

/-- [rime_earned::fixed_set::transcript::{rime_earned::fixed_set::transcript::Transcript}::fits]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.Transcript.fits
  (self : fixed_set.transcript.Transcript) (j : Std.U16) (x : Slice Std.U8) :
  Result Bool
  := do
  let x1 ← fixed_set.transcript.Transcript.listed self x
  match self.round with
  | 1#uscalar =>
    let i ← fixed_set.describe.Description.t self.d
    let i1 ← i + 1#u16
    let s := alloc.vec.Vec.deref x1.entry
    fixed_set.transcript.Transcript.empty_deals self j i1 s
  | 2#uscalar => fixed_set.transcript.Transcript.is_signed self j x1
  | 3#uscalar => ok true
  | _ =>
    let s := alloc.vec.Vec.deref x1.entry
    fixed_set.transcript.Transcript.opens_image self j s

/-- [rime_earned::fixed_set::transcript::concat]: loop body 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.transcript.concat_loop.body
  (list : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ← Slice.index_usize list a
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::transcript::concat]: loop 0:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.transcript.concat_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.transcript.concat_loop.body list iter1
      out1)
    (iter, out)

/-- [rime_earned::fixed_set::transcript::concat]:
    Source: 'rime-earned/src/fixed_set/transcript.rs' -/
def _root_.rime_earned.fixed_set.transcript.concat
  (list : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len list
  fixed_set.transcript.concat_loop { start := 0#usize, «end» := i } list
    (alloc.vec.Vec.new Std.U8)

end rime_earned
