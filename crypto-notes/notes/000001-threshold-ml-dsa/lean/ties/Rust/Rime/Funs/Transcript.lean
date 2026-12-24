-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Describe
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Gate
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::transcript::require]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.require
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::transcript::{rime::transcript::Transcript}::view]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.view
  (self : transcript.Transcript) : Result (Array Std.U8 64#usize) := do
  let i := alloc.vec.Vec.len self.views
  let i1 ← i - 1#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    64#usize)) self.views i1

/-- [rime::transcript::{rime::transcript::Transcript}::deal_digest]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.deal_digest
  (self : transcript.Transcript) (i : Std.U16) (j : Std.U16)
  (deal : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let f ← frame.h self.d.row s
  let s1 ← lift (Array.to_slice self.d.pid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.word f2 j
  let f4 ← frame.Framed.part f3 deal
  frame.Framed.public 64#usize f4

/-- [rime::transcript::{rime::transcript::Transcript}::coin_digest]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.coin_digest
  (self : transcript.Transcript) (j : Std.U16) (coin : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let f ← frame.h self.d.row s
  let s1 ← lift (Array.to_slice self.d.pid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.part f2 coin
  let i ← params.Row.coin_len self.d.row
  let w ← frame.Framed.stream f3 i
  let s2 := alloc.vec.Vec.deref w
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [rime::transcript::{rime::transcript::Transcript}::new]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.new
  (d : describe.Description) : Result transcript.Transcript := do
  let views ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U8 64#usize)) d.pid
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  ok
    {
      d,
      round := 1#u16,
      views,
      entries := (alloc.vec.Vec.new (alloc.vec.Vec transcript.Listed)),
      rho := a,
      sid := a1,
      «public» := (alloc.vec.Vec.new Std.U8)
    }

/-- [rime::transcript::entry_digest]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.entry_digest
  (entry : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 101#u8, 110#u8, 116#u8, 114#u8, 121#u8 ]))
  let f ← frame.hk s
  let f1 ← frame.Framed.part f entry
  frame.Framed.public 64#usize f1

/-- [rime::transcript::{rime::transcript::Transcript}::signed]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.signed
  (self : transcript.Transcript) (j : Std.U16) (entry : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
  let f ← frame.hk s
  let a ← transcript.Transcript.view self
  let s1 ← lift (Array.to_slice a)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.round
  let f3 ← frame.Framed.word f2 j
  let a1 ← transcript.entry_digest entry
  let s2 ← lift (Array.to_slice a1)
  let f4 ← frame.Framed.part f3 s2
  frame.Framed.public 64#usize f4

/-- [rime::transcript::{rime::transcript::Transcript}::entry]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.entry
  (self : transcript.Transcript) (k : Std.Usize) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i ← k - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      transcript.Listed)) self.entries i
  let i1 ← lift (core.convert.num.FromUsizeU16.from j)
  let i2 ← i1 - 1#usize
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      transcript.Listed) v i2
  ok (alloc.vec.Vec.deref l.entry)

/-- [rime::transcript::{rime::transcript::Transcript}::image_pad]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.image_pad
  (self : transcript.Transcript) (j : Std.U16) (opening : Slice Std.U8)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 105#u8, 109#u8, 97#u8, 103#u8, 101#u8
        ]))
  let f ← frame.h self.d.row s
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.views 2#usize
  let s1 ← lift (Array.to_slice a)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.part f2 opening
  frame.Framed.stream f3 len

/-- [rime::transcript::first]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.first
  (failed : Std.U16) (j : Std.U16) (passes : Bool) : Result Std.U16 := do
  if failed = 0#u16
  then if passes
       then ok failed
       else ok j
  else ok failed

/-- [rime::transcript::listed_deal]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.listed_deal
  (row : params.Row) (first : Slice Std.U8) (i : Std.U16) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i1 ← params.Row.coin_len row
  let i2 ← 32#usize + i1
  let i3 ← j - i
  let i4 ← i3 - 1#u16
  let i5 ← lift (core.convert.num.FromUsizeU16.from i4)
  let i6 ← 64#usize * i5
  let «at» ← i2 + i6
  let i7 ← «at» + 64#usize
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) first { start := «at», «end» := i7 }

/-- [rime::transcript::{rime::transcript::Transcript}::opens_deal]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.opens_deal
  (self : transcript.Transcript) (i : Std.U16) (j : Std.U16)
  (deal : Slice Std.U8) :
  Result Bool
  := do
  let s ← transcript.Transcript.entry self 1#usize i
  let s1 ← transcript.listed_deal self.d.row s i j
  let a ← transcript.Transcript.deal_digest self i j deal
  let s2 ← lift (Array.to_slice a)
  wipe.same s1 s2

/-- [rime::transcript::private_len]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.private_len
  (row : params.Row) (i : Std.U16) (j : Std.U16) : Result Std.Usize := do
  let v ← sets.sent row.t row.n i j
  let i1 := alloc.vec.Vec.len v
  let i2 ← 32#usize * i1
  params.KEM + i2

/-- [rime::transcript::{rime::transcript::Transcript}::sig_len]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.sig_len
  (self : transcript.Transcript) : Result Std.Usize := do
  if self.round = 2#u16
  then ok params.SIGNATURE
  else ok 0#usize

/-- [rime::transcript::entry_len]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.entry_len
  (row : params.Row) (k : Std.U16) (j : Std.U16) : Result Std.Usize := do
  let v ← sets.dealt row.t row.n j
  let dealt := alloc.vec.Vec.len v
  let i ← row.n - j
  let above ← lift (core.convert.num.FromUsizeU16.from i)
  match k with
  | 1#uscalar =>
    let i1 ← params.Row.coin_len row
    let i2 ← 32#usize + i1
    let i3 ← 64#usize * above
    i2 + i3
  | 2#uscalar => params.KEM + 32#usize
  | 3#uscalar =>
    let i1 ← 64#usize * above
    let i2 ← params.Row.ids_len row j
    let i3 ← i1 + i2
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize dealt 1#usize
    let i5 ← 64#usize * i4
    let i6 ← i3 + i5
    let i7 ← params.Row.image_len row
    let i8 ← i7 * dealt
    i6 + i8
  | _ =>
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize dealt 1#usize
    let i2 ← gate.dealers_below row j
    let i3 ← i1 + i2
    48#usize * i3

/-- [rime::transcript::{rime::transcript::Transcript}::listed_len]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.listed_len
  (self : transcript.Transcript) (j : Std.U16) : Result Std.Usize := do
  let i ← transcript.entry_len self.d.row self.round j
  let i1 ← transcript.Transcript.sig_len self
  i + i1

/-- [rime::transcript::{rime::transcript::Transcript}::listed_lens]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.listed_lens_loop.body
  (self : transcript.Transcript) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← transcript.Transcript.listed_len self j
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [rime::transcript::{rime::transcript::Transcript}::listed_lens]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.listed_lens_loop
  (iter : core.ops.range.Range Std.U16) (self : transcript.Transcript)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => transcript.Transcript.listed_lens_loop.body self
      iter1 out1)
    (iter, out)

/-- [rime::transcript::{rime::transcript::Transcript}::listed_lens]:
    Source: 'rime/src/transcript.rs' -/
@[reducible]
def _root_.rime.transcript.Transcript.listed_lens
  (self : transcript.Transcript) («end» : Std.U16) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  transcript.Transcript.listed_lens_loop { start := 1#u16, «end» } self
    (alloc.vec.Vec.new Std.Usize)

/-- [rime::transcript::parts]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.parts_loop.body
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

/-- [rime::transcript::parts]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.parts_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (lens : Slice Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, at1) => transcript.parts_loop.body b lens iter1 out1
      at1)
    (iter, out, «at»)

/-- [rime::transcript::parts]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.parts
  (b : Slice Std.U8) (lens : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len lens
  transcript.parts_loop { start := 0#usize, «end» := i } b lens
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 0#usize

/-- [rime::transcript::total]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.total_loop.body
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

/-- [rime::transcript::total]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.total_loop
  (iter : core.ops.range.Range Std.Usize) (lens : Slice Std.Usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => transcript.total_loop.body lens iter1 sum1)
    (iter, sum)

/-- [rime::transcript::total]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.total (lens : Slice Std.Usize) : Result Std.Usize := do
  let i := Slice.len lens
  transcript.total_loop { start := 0#usize, «end» := i } lens 0#usize

/-- [rime::transcript::split]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.split
  (b : Slice Std.U8) (lens : Slice Std.Usize) (refusal : Abort) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← transcript.total lens
  let i1 := Slice.len b
  if i = i1
  then let v ← transcript.parts b lens
       ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err refusal)

/-- [rime::transcript::{rime::transcript::Transcript}::coins]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.coins_loop.body
  (self : transcript.Transcript) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let s ← transcript.Transcript.entry self 2#usize j
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
        { start := params.KEM }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [rime::transcript::{rime::transcript::Transcript}::coins]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.coins_loop
  (iter : core.ops.range.Range Std.U16) (self : transcript.Transcript)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transcript.Transcript.coins_loop.body self iter1
      out1)
    (iter, out)

/-- [rime::transcript::{rime::transcript::Transcript}::coins]:
    Source: 'rime/src/transcript.rs' -/
@[reducible]
def _root_.rime.transcript.Transcript.coins
  (self : transcript.Transcript) («end» : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  transcript.Transcript.coins_loop { start := 1#u16, «end» } self
    (alloc.vec.Vec.new Std.U8)

/-- [rime::transcript::{rime::transcript::Transcript}::toss]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.toss
  (self : transcript.Transcript) : Result transcript.Transcript := do
  let i ← self.d.row.n + 1#u16
  let coins ← transcript.Transcript.coins self i
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 114#u8, 104#u8, 111#u8
        ]))
  let f ← frame.h self.d.row s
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
  let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut self.sid)
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) both
      { start := 32#usize }
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let a1 := to_slice_mut_back s5
  let a2 := to_slice_mut_back1 s8
  ok { self with rho := a1, sid := a2 }

/-- [rime::transcript::{rime::transcript::Transcript}::put_image]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.put_image
  (self : transcript.Transcript) (strings : Slice (alloc.vec.Vec Std.U8))
  (c : Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let j ← sets.dealer c
  let i ← params.Row.image_len self.d.row
  let v ← sets.dealt self.d.row.t self.d.row.n j
  let s := alloc.vec.Vec.deref v
  let i1 ← sets.index s c
  let i2 ← i * i1
  let «at» ← 64#usize + i2
  let i3 ← lift (core.convert.num.FromUsizeU16.from j)
  let i4 ← i3 - 1#usize
  let v1 ← Slice.index_usize strings i4
  let i5 ← params.Row.image_len self.d.row
  let i6 ← «at» + i5
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v1
      { start := «at», «end» := i6 }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [rime::transcript::{rime::transcript::Transcript}::put_images]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.put_images_loop.body
  (self : transcript.Transcript) (strings : Slice (alloc.vec.Vec Std.U8))
  (all : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize all m
    let out1 ← transcript.Transcript.put_image self strings i out
    ok (cont (iter1, out1))

/-- [rime::transcript::{rime::transcript::Transcript}::put_images]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.put_images_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.Transcript)
  (strings : Slice (alloc.vec.Vec Std.U8)) (all : Slice Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transcript.Transcript.put_images_loop.body self
      strings all iter1 out1)
    (iter, out)

/-- [rime::transcript::{rime::transcript::Transcript}::put_images]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.put_images
  (self : transcript.Transcript) (strings : Slice (alloc.vec.Vec Std.U8))
  (all : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len all
  transcript.Transcript.put_images_loop { start := 0#usize, «end» := i } self
    strings all out

/-- [rime::transcript::{rime::transcript::Transcript}::ids]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.ids
  (self : transcript.Transcript) (j : Std.U16) : Result (Slice Std.U8) := do
  let i ← self.d.row.n - j
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let «at» ← 64#usize * i1
  let s ← transcript.Transcript.entry self 3#usize j
  let i2 ← params.Row.ids_len self.d.row j
  let i3 ← «at» + i2
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s { start := «at», «end» := i3 }

/-- [rime::transcript::{rime::transcript::Transcript}::put_ids]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.put_ids_loop.body
  (self : transcript.Transcript) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let s ← transcript.Transcript.ids self j
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::transcript::{rime::transcript::Transcript}::put_ids]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.put_ids_loop
  (iter : core.ops.range.Range Std.U16) (self : transcript.Transcript)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transcript.Transcript.put_ids_loop.body self iter1
      out1)
    (iter, out)

/-- [rime::transcript::{rime::transcript::Transcript}::put_ids]:
    Source: 'rime/src/transcript.rs' -/
@[reducible]
def _root_.rime.transcript.Transcript.put_ids
  (self : transcript.Transcript) («end» : Std.U16) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  transcript.Transcript.put_ids_loop { start := 1#u16, «end» } self out

/-- [rime::transcript::{rime::transcript::Transcript}::publish]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.publish
  (self : transcript.Transcript) (strings : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.rho)
  let s1 ← lift (Array.to_slice self.sid)
  let out ← pack.join s s1
  let i ← self.d.row.n + 1#u16
  let out1 ← transcript.Transcript.put_ids self i out
  let v ← sets.pieces self.d.row.t self.d.row.n
  let s2 := alloc.vec.Vec.deref v
  transcript.Transcript.put_images self strings s2 out1

/-- [rime::transcript::{rime::transcript::Transcript}::opened]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.opened
  (self : transcript.Transcript) (j : Std.U16) (opening : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← transcript.Transcript.entry self 3#usize j
  let i ← self.d.row.n - j
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← 64#usize * i1
  let i3 ← params.Row.ids_len self.d.row j
  let i4 ← i2 + i3
  let hidden ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i4 }
  let i5 := Slice.len hidden
  let w ← transcript.Transcript.image_pad self j opening i5
  let s1 := alloc.vec.Vec.deref w
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s3 ← wipe.xor s2 hidden
  ok (deref_mut_back s3)

/-- [rime::transcript::{rime::transcript::Transcript}::all_opened]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.all_opened_loop.body
  (self : transcript.Transcript) (listed : Slice transcript.Listed)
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
    let v ← transcript.Transcript.opened self i1 s
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime::transcript::{rime::transcript::Transcript}::all_opened]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.all_opened_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.Transcript)
  (listed : Slice transcript.Listed)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => transcript.Transcript.all_opened_loop.body self
      listed iter1 out1)
    (iter, out)

/-- [rime::transcript::{rime::transcript::Transcript}::all_opened]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.all_opened
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len listed
  transcript.Transcript.all_opened_loop { start := 0#usize, «end» := i } self
    listed (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::transcript::listed_gate]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.listed_gate
  (row : params.Row) (listed : Slice transcript.Listed) (l : Std.U16)
  (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i ← lift (core.convert.num.FromUsizeBool.from (l <= row.t))
  let i1 ← lift (core.convert.num.FromUsizeU16.from j)
  let i2 ← i + i1
  let i3 ← i2 - 1#usize
  let «at» ← gate.GATE * i3
  let i4 ← lift (core.convert.num.FromUsizeU16.from l)
  let i5 ← i4 - 1#usize
  let l1 ← Slice.index_usize listed i5
  let i6 ← «at» + gate.GATE
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    l1.entry { start := «at», «end» := i6 }

/-- [rime::transcript::remove_gates]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.remove_gates_loop.body
  (row : params.Row) (listed : Slice transcript.Listed) (j : Std.U16)
  (iter : core.ops.range.Range Std.U16) (opening : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Slice Std.U8)) (Slice
    Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done opening)
  | some l =>
    let s ← transcript.listed_gate row listed l j
    let opening1 ← wipe.xor opening s
    ok (cont (iter1, opening1))

/-- [rime::transcript::remove_gates]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.remove_gates_loop
  (iter : core.ops.range.Range Std.U16) (row : params.Row)
  (listed : Slice transcript.Listed) (j : Std.U16) (opening : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, opening1) => transcript.remove_gates_loop.body row listed j
      iter1 opening1)
    (iter, opening)

/-- [rime::transcript::remove_gates]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.remove_gates
  (row : params.Row) (listed : Slice transcript.Listed) (j : Std.U16)
  («end» : Std.U16) (opening : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← j + 1#u16
  transcript.remove_gates_loop { start := i, «end» } row listed j opening

/-- [rime::transcript::opening_of]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.opening_of
  (row : params.Row) (listed : Slice transcript.Listed) (j : Std.U16) :
  Result transcript.Listed
  := do
  let deals ← lift (core.convert.num.FromU16Bool.from (j <= row.t))
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let l ← Slice.index_usize listed i1
  let i2 ← lift (core.convert.num.FromUsizeU16.from deals)
  let i3 ← gate.GATE * i2
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      l.entry { «end» := i3 }
  let entry ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i4 ← row.n + 1#u16
  let i5 ← deals * i4
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut entry)
  let s2 ← transcript.remove_gates row listed j i5 s1
  let entry1 := deref_mut_back s2
  ok { entry := entry1, sig := (alloc.vec.Vec.new Std.U8) }

/-- [rime::transcript::openings]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.openings_loop.body
  (row : params.Row) (listed : Slice transcript.Listed)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec transcript.Listed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    transcript.Listed)) (alloc.vec.Vec transcript.Listed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let l ← transcript.opening_of row listed i1
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [rime::transcript::openings]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.openings_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (listed : Slice transcript.Listed) (out : alloc.vec.Vec transcript.Listed) :
  Result (alloc.vec.Vec transcript.Listed)
  := do
  loop
    (fun (iter1, out1) => transcript.openings_loop.body row listed iter1 out1)
    (iter, out)

/-- [rime::transcript::openings]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.openings
  (row : params.Row) (listed : Slice transcript.Listed) :
  Result (alloc.vec.Vec transcript.Listed)
  := do
  let i := Slice.len listed
  transcript.openings_loop { start := 0#usize, «end» := i } row listed
    (alloc.vec.Vec.new transcript.Listed)

/-- [rime::transcript::{rime::transcript::Transcript}::strings]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.strings
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  if self.d.row.bound
  then
    let v ← transcript.openings self.d.row listed
    let s := alloc.vec.Vec.deref v
    transcript.Transcript.all_opened self s
  else transcript.Transcript.all_opened self listed

/-- [rime::transcript::has_images]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.has_images (x : Slice Std.U8) : Result Bool := do
  let i := Slice.len x
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 64#usize
  let images ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x { start := i1 }
  let i2 := Slice.len images
  let i3 ← i2 / 736#usize
  let v ← pack.take images 23#u32 i3
  let s := alloc.vec.Vec.deref v
  pack.below s fips.Q

/-- [rime::transcript::too_wide]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.too_wide_loop.body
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
    let b ← transcript.has_images s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime::transcript::too_wide]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.too_wide_loop
  (iter : core.ops.range.Range Std.Usize)
  (strings : Slice (alloc.vec.Vec Std.U8)) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => transcript.too_wide_loop.body strings iter1
      failed1)
    (iter, failed)

/-- [rime::transcript::too_wide]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.too_wide
  (strings : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len strings
  transcript.too_wide_loop { start := 0#usize, «end» := i } strings 0#u16

/-- [rime::transcript::has_zeros]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.has_zeros (x : Slice Std.U8) : Result Bool := do
  let i := Slice.len x
  let head ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 64#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) x { «end» := head }
  let a := Array.repeat 64#usize 0#u8
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := head }
  wipe.same s s1

/-- [rime::transcript::unopened]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.unopened_loop.body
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
    let b ← transcript.has_zeros s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime::transcript::unopened]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.unopened_loop
  (iter : core.ops.range.Range Std.Usize)
  (strings : Slice (alloc.vec.Vec Std.U8)) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => transcript.unopened_loop.body strings iter1
      failed1)
    (iter, failed)

/-- [rime::transcript::unopened]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.unopened
  (strings : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len strings
  transcript.unopened_loop { start := 0#usize, «end» := i } strings 0#u16

/-- [rime::transcript::{rime::transcript::Transcript}::test_fourth]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.test_fourth
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let strings ← transcript.Transcript.strings self listed
  let s := alloc.vec.Vec.deref strings
  let i ← transcript.unopened s
  let r ← transcript.require i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref strings
    let i1 ← transcript.too_wide s1
    let r1 ← transcript.require i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref strings
      let v ← transcript.Transcript.publish self s2
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::transcript::{rime::transcript::Transcript}::opens_coin]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.opens_coin
  (self : transcript.Transcript) (j : Std.U16) (entry : Slice Std.U8) :
  Result Bool
  := do
  let s ← transcript.Transcript.entry self 1#usize j
  let i ← params.Row.coin_len self.d.row
  let i1 ← 32#usize + i
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) s { start := 32#usize, «end» := i1 }
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
      { start := params.KEM }
  let v ← transcript.Transcript.coin_digest self j s2
  let s3 := alloc.vec.Vec.deref v
  wipe.same s1 s3

/-- [rime::transcript::{rime::transcript::Transcript}::false_coin]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.false_coin_loop.body
  (self : transcript.Transcript) (listed : Slice transcript.Listed)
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
    let b ← transcript.Transcript.opens_coin self i3 s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime::transcript::{rime::transcript::Transcript}::false_coin]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.false_coin_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.Transcript)
  (listed : Slice transcript.Listed) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => transcript.Transcript.false_coin_loop.body self
      listed iter1 failed1)
    (iter, failed)

/-- [rime::transcript::{rime::transcript::Transcript}::false_coin]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.false_coin
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result Std.U16
  := do
  let i := Slice.len listed
  transcript.Transcript.false_coin_loop { start := 0#usize, «end» := i } self
    listed 0#u16

/-- [rime::transcript::{rime::transcript::Transcript}::is_signed]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.is_signed
  (self : transcript.Transcript) (j : Std.U16) (x : transcript.Listed) :
  Result Bool
  := do
  let s ← describe.Description.key self.d j
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
  let s2 := alloc.vec.Vec.deref x.entry
  let a ← transcript.Transcript.signed self j s2
  let s3 ← lift (Array.to_slice a)
  let s4 := alloc.vec.Vec.deref x.sig
  describe.identity_verify s s1 s3 s4

/-- [rime::transcript::{rime::transcript::Transcript}::unsigned]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.unsigned_loop.body
  (self : transcript.Transcript) (listed : Slice transcript.Listed)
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
    let b ← transcript.Transcript.is_signed self i3 l
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime::transcript::{rime::transcript::Transcript}::unsigned]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.unsigned_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.Transcript)
  (listed : Slice transcript.Listed) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => transcript.Transcript.unsigned_loop.body self
      listed iter1 failed1)
    (iter, failed)

/-- [rime::transcript::{rime::transcript::Transcript}::unsigned]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.unsigned
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result Std.U16
  := do
  let i := Slice.len listed
  transcript.Transcript.unsigned_loop { start := 0#usize, «end» := i } self
    listed 0#u16

/-- [rime::transcript::invalid_key]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.invalid_key_loop.body
  (listed : Slice transcript.Listed) (iter : core.ops.range.Range Std.Usize)
  (failed : Std.U16) :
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
        l.entry { «end» := params.KEM }
    let b ← ext.kem_valid s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime::transcript::invalid_key]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.invalid_key_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice transcript.Listed)
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => transcript.invalid_key_loop.body listed iter1
      failed1)
    (iter, failed)

/-- [rime::transcript::invalid_key]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.invalid_key
  (listed : Slice transcript.Listed) : Result Std.U16 := do
  let i := Slice.len listed
  transcript.invalid_key_loop { start := 0#usize, «end» := i } listed 0#u16

/-- [rime::transcript::convict]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.convict
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party failed))

/-- [rime::transcript::{rime::transcript::Transcript}::test_second]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.test_second
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← transcript.Transcript.unsigned self listed
  let r ← transcript.require i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← transcript.invalid_key listed
    let r1 ← transcript.convict i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← transcript.Transcript.false_coin self listed
      transcript.convict i2
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [rime::transcript::{rime::transcript::Transcript}::empty_deal]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.empty_deal
  (self : transcript.Transcript) (i : Std.U16) (j : Std.U16)
  (entry : Slice Std.U8) :
  Result Bool
  := do
  let v ← sets.sent self.d.row.t self.d.row.n i j
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then
    let s ← transcript.listed_deal self.d.row entry i j
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a ← transcript.Transcript.deal_digest self i j s1
    let s2 ← lift (Array.to_slice a)
    wipe.same s s2
  else ok true

/-- [rime::transcript::{rime::transcript::Transcript}::empty_deals]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.empty_deals_loop.body
  (self : transcript.Transcript) (i : Std.U16) (entry : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some j =>
    let b ← transcript.Transcript.empty_deal self i j entry
    ok (cont (iter1, fine && b))

/-- [rime::transcript::{rime::transcript::Transcript}::empty_deals]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.empty_deals_loop
  (iter : core.ops.range.Range Std.U16) (self : transcript.Transcript)
  (i : Std.U16) (entry : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => transcript.Transcript.empty_deals_loop.body self i
      entry iter1 fine1)
    (iter, fine)

/-- [rime::transcript::{rime::transcript::Transcript}::empty_deals]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.empty_deals
  (self : transcript.Transcript) (i : Std.U16) («end» : Std.U16)
  (entry : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← i + 1#u16
  transcript.Transcript.empty_deals_loop { start := i1, «end» } self i entry
    true

/-- [rime::transcript::{rime::transcript::Transcript}::false_empty]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.false_empty_loop.body
  (self : transcript.Transcript) (listed : Slice transcript.Listed)
  («end» : Std.U16) (iter : core.ops.range.Range Std.Usize) (failed : Std.U16)
  :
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
    let b ← transcript.Transcript.empty_deals self i3 «end» s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime::transcript::{rime::transcript::Transcript}::false_empty]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.false_empty_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.Transcript)
  (listed : Slice transcript.Listed) («end» : Std.U16) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => transcript.Transcript.false_empty_loop.body self
      listed «end» iter1 failed1)
    (iter, failed)

/-- [rime::transcript::{rime::transcript::Transcript}::false_empty]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.false_empty
  (self : transcript.Transcript) (listed : Slice transcript.Listed)
  («end» : Std.U16) :
  Result Std.U16
  := do
  let i := Slice.len listed
  transcript.Transcript.false_empty_loop { start := 0#usize, «end» := i } self
    listed «end» 0#u16

/-- [rime::transcript::{rime::transcript::Transcript}::test]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.test
  (self : transcript.Transcript) (listed : Slice transcript.Listed) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  match self.round with
  | 1#uscalar =>
    let i ← self.d.row.n + 1#u16
    let i1 ← transcript.Transcript.false_empty self listed i
    let r ← transcript.require i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | 2#uscalar =>
    let r ← transcript.Transcript.test_second self listed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | 3#uscalar => ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
  | _ => transcript.Transcript.test_fourth self listed

/-- [rime::transcript::entry_digests]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.entry_digests_loop.body
  (listed : Slice transcript.Listed) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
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
    let a1 ← transcript.entry_digest s
    let s1 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [rime::transcript::entry_digests]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.entry_digests_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice transcript.Listed)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transcript.entry_digests_loop.body listed iter1 out1)
    (iter, out)

/-- [rime::transcript::entry_digests]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.entry_digests
  (listed : Slice transcript.Listed) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len listed
  transcript.entry_digests_loop { start := 0#usize, «end» := i } listed
    (alloc.vec.Vec.new Std.U8)

/-- [rime::transcript::{rime::transcript::Transcript}::close]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.close
  (self : transcript.Transcript) (listed : alloc.vec.Vec transcript.Listed) :
  Result ((core.result.Result Unit Abort) × transcript.Transcript)
  := do
  let s := alloc.vec.Vec.deref listed
  let r ← transcript.Transcript.test self s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      lift (Array.to_slice
        (Array.make 4#usize [ 118#u8, 105#u8, 101#u8, 119#u8 ]))
    let f ← frame.hk s1
    let a ← transcript.Transcript.view { self with «public» := val }
    let s2 ← lift (Array.to_slice a)
    let f1 ← frame.Framed.part f s2
    let f2 ← frame.Framed.word f1 self.round
    let s3 := alloc.vec.Vec.deref listed
    let v ← transcript.entry_digests s3
    let s4 := alloc.vec.Vec.deref v
    let f3 ← frame.Framed.part f2 s4
    let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let f4 ← frame.Framed.part f3 s5
    let view ← frame.Framed.public 64#usize f4
    let v1 ← alloc.vec.Vec.push self.views view
    let v2 ← alloc.vec.Vec.push self.entries listed
    let self1 ←
      if self.round = 2#u16
      then
        transcript.Transcript.toss
          { self with views := v1, entries := v2, «public» := val }
      else ok { self with views := v1, entries := v2, «public» := val }
    let i ← self1.round + 1#u16
    ok (core.result.Result.Ok (), { self1 with round := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime::transcript::{rime::transcript::Transcript}::listed]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.listed
  (self : transcript.Transcript) (x : Slice Std.U8) :
  Result transcript.Listed
  := do
  let i := Slice.len x
  let i1 ← transcript.Transcript.sig_len self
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

/-- [rime::transcript::{rime::transcript::Transcript}::all_listed]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.Transcript.all_listed_loop.body
  (self : transcript.Transcript) (list : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec transcript.Listed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    transcript.Listed)) (alloc.vec.Vec transcript.Listed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ← Slice.index_usize list a
    let s := alloc.vec.Vec.deref v
    let l ← transcript.Transcript.listed self s
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [rime::transcript::{rime::transcript::Transcript}::all_listed]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.Transcript.all_listed_loop
  (iter : core.ops.range.Range Std.Usize) (self : transcript.Transcript)
  (list : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec transcript.Listed)
  :
  Result (alloc.vec.Vec transcript.Listed)
  := do
  loop
    (fun (iter1, out1) => transcript.Transcript.all_listed_loop.body self list
      iter1 out1)
    (iter, out)

/-- [rime::transcript::{rime::transcript::Transcript}::all_listed]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.Transcript.all_listed
  (self : transcript.Transcript) (list : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec transcript.Listed)
  := do
  let i := Slice.len list
  transcript.Transcript.all_listed_loop { start := 0#usize, «end» := i } self
    list (alloc.vec.Vec.new transcript.Listed)

/-- [rime::transcript::concat]: loop body 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop_body]
def _root_.rime.transcript.concat_loop.body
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

/-- [rime::transcript::concat]: loop 0:
    Source: 'rime/src/transcript.rs' -/
@[rust_loop]
def _root_.rime.transcript.concat_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transcript.concat_loop.body list iter1 out1)
    (iter, out)

/-- [rime::transcript::concat]:
    Source: 'rime/src/transcript.rs' -/
def _root_.rime.transcript.concat
  (list : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len list
  transcript.concat_loop { start := 0#usize, «end» := i } list
    (alloc.vec.Vec.new Std.U8)

end rime
