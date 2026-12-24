-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::frame::{rime::frame::Framed}::new]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.Framed.new
  (form : Slice Std.U8) (tag : Slice Std.U8) : Result frame.Framed := do
  let head ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let i := Slice.len form
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) head { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s form
  let head1 := index_mut_back s1
  let i1 := Slice.len form
  let i2 := Slice.len form
  let i3 := Slice.len tag
  let i4 ← i2 + i3
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      head1 { start := i1, «end» := i4 }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 tag
  let head2 := index_mut_back1 s3
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) head2
  ok { input := w }

/-- [rime::frame::h]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.h (row : params.Row) (tag : Slice Std.U8) : Result frame.Framed := do
  let b ← params.Suite.shaped row.suite
  let form ←
    if b
    then
      do
      let f ← params.Row.form row
      let i ← params.Suite.set row.suite
      match f with
      | params.Form.Masked =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 15#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 15#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Flags =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Open =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Stamped =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Plain =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Clear =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 21#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 104#u8, 97#u8,
              112#u8, 101#u8, 100#u8, 45#u8, 102#u8, 108#u8, 97#u8, 103#u8,
              115#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
    else
      do
      let f ← params.Row.form row
      let i ← params.Suite.set row.suite
      match f with
      | params.Form.Masked =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 15#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 109#u8, 97#u8, 115#u8,
              107#u8, 101#u8, 100#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 15#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 109#u8, 97#u8, 115#u8,
              107#u8, 101#u8, 100#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Flags =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 14#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 102#u8, 108#u8, 97#u8,
              103#u8, 115#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 14#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 102#u8, 108#u8, 97#u8,
              103#u8, 115#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
      | params.Form.Open =>
        ok (Array.to_slice
          (Array.make 13#usize [
            114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 111#u8, 112#u8, 101#u8,
            110#u8, 45#u8, 54#u8, 53#u8, 47#u8
            ]))
      | params.Form.Stamped =>
        ok (Array.to_slice
          (Array.make 16#usize [
            114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 115#u8, 116#u8, 97#u8,
            109#u8, 112#u8, 101#u8, 100#u8, 45#u8, 56#u8, 55#u8, 47#u8
            ]))
      | params.Form.Plain =>
        ok (Array.to_slice
          (Array.make 14#usize [
            114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 112#u8, 108#u8, 97#u8,
            105#u8, 110#u8, 45#u8, 56#u8, 55#u8, 47#u8
            ]))
      | params.Form.Clear =>
        match i with
        | 65#uscalar =>
          ok (Array.to_slice
            (Array.make 14#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 99#u8, 108#u8, 101#u8,
              97#u8, 114#u8, 45#u8, 54#u8, 53#u8, 47#u8
              ]))
        | _ =>
          ok (Array.to_slice
            (Array.make 14#usize [
              114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 99#u8, 108#u8, 101#u8,
              97#u8, 114#u8, 45#u8, 56#u8, 55#u8, 47#u8
              ]))
  frame.Framed.new form tag

/-- [rime::frame::{rime::frame::Framed}::public]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.Framed.public
  (N : Std.Usize) (self : frame.Framed) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let v := self.input
  let s := alloc.vec.Vec.deref v
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s2 ← hash.shake256 s s1
  ok (to_slice_mut_back s2)

/-- [rime::frame::{rime::frame::Framed}::part]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.Framed.part
  (self : frame.Framed) (x : Slice Std.U8) : Result frame.Framed := do
  let v := self.input
  let i := alloc.vec.Vec.len v
  let i1 ← i + 8#usize
  let i2 := Slice.len x
  let i3 ← i1 + i2
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i3
  let grown ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s := alloc.vec.Vec.deref v
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 grown s
  let i4 := Slice.len x
  let i5 ← lift (UScalar.cast .U64 i4)
  let a ← lift (core.num.U64.to_le_bytes i5)
  let s1 ← lift (Array.to_slice a)
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 x
  ok { input := v4 }

/-- [rime::frame::{rime::frame::Framed}::word]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.Framed.word
  (self : frame.Framed) (x : Std.U16) : Result frame.Framed := do
  let a ← lift (core.num.U16.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  frame.Framed.part self s

/-- [rime::frame::{rime::frame::Framed}::stream]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.Framed.stream
  (self : frame.Framed) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := self.input
  let s := alloc.vec.Vec.deref v1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← hash.shake256 s s1
  let v2 := deref_mut_back s2
  ok v2

/-- [rime::frame::{rime::frame::Framed}::secret]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.Framed.secret
  (N : Std.Usize) (self : frame.Framed) :
  Result (wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) a
  let v := self.input
  let s := alloc.vec.Vec.deref v
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let s2 ← hash.shake256 s s1
  let a1 := index_mut_back s2
  ok a1

/-- [rime::frame::NONCE]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.NONCE : Std.U8 := 2#u8

/-- [rime::frame::message_hash]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.message_hash
  (tr : Array Std.U8 64#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice tr)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let input1 ← alloc.vec.Vec.push input 0#u8
  let i := Slice.len ctx
  let i1 ← lift (UScalar.cast .U8 i)
  let input2 ← alloc.vec.Vec.push input1 i1
  let input3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 ctx
  let input4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input3 msg
  let out := Array.repeat 64#usize 0#u8
  let s1 := alloc.vec.Vec.deref input4
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s3 ← hash.shake256 s1 s2
  ok (to_slice_mut_back s3)

/-- [rime::frame::commitment_hash]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.commitment_hash
  (level : params.Level) (mu : Array Std.U8 64#usize)
  (w1 : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice mu)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let input1 ← pack.put input w1 4#u32
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 level.hash
  let s1 := alloc.vec.Vec.deref input1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s3 ← hash.shake256 s1 s2
  ok (deref_mut_back s3)

/-- [rime::frame::ESTIMATE]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.ESTIMATE : Std.U8 := 10#u8

/-- [rime::frame::PIECE]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.PIECE : Std.U8 := 7#u8

/-- [rime::frame::ID]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.ID : Std.U8 := 1#u8

/-- [rime::frame::pair_number]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.pair_number (i : Std.U16) (j : Std.U16) : Result Std.U32 := do
  let (low, high) ← if i < j
                    then ok (i, j)
                    else ok (j, i)
  let i1 ← lift (core.convert.num.FromU32U16.from low)
  let i2 ← i1 <<< 8#i32
  let i3 ← lift (core.convert.num.FromU32U16.from high)
  let i4 ← i3 <<< 20#i32
  ok (i2 ||| i4)

/-- [rime::frame::hk]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.hk (tag : Slice Std.U8) : Result frame.Framed := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  frame.Framed.new s tag

/-- [rime::frame::key_hash]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.key_hash (pk : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ← hash.shake256 pk s
  ok (to_slice_mut_back s1)

/-- [rime::frame::COIN]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.COIN : Std.U8 := 5#u8

/-- [rime::frame::coins]: loop body 0:
    Source: 'rime/src/frame.rs' -/
@[rust_loop_body]
def _root_.rime.frame.coins_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (blocks : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 136#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.U64))) (wipe.Wiped (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        136#usize)) blocks j
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 8#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i ← lift (core.num.U64.from_le_bytes word1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out j
    let v := index_mut_back i
    ok (cont (iter1, blocks, v))

/-- [rime::frame::coins]: loop 0:
    Source: 'rime/src/frame.rs' -/
@[rust_loop]
def _root_.rime.frame.coins_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : wipe.Wiped (alloc.vec.Vec Std.U64)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, blocks1, out1) => frame.coins_loop.body iter1 blocks1 out1)
    (iter, blocks, out)

/-- [rime::frame::coins]:
    Source: 'rime/src/frame.rs' -/
def _root_.rime.frame.coins
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U64))
  := do
  let blocks ← hash.f key frame.COIN 0#u32 count label
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v
  frame.coins_loop { start := 0#usize, «end» := count } blocks out

/-- [rime::frame::MASK]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.MASK : Std.U8 := 3#u8

/-- [rime::frame::TAG]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.TAG : Std.U8 := 4#u8

/-- [rime::frame::SEED]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.SEED : Std.U8 := 8#u8

/-- [rime::frame::BLUR]
    Source: 'rime/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime.frame.BLUR : Std.U8 := 9#u8

end rime
