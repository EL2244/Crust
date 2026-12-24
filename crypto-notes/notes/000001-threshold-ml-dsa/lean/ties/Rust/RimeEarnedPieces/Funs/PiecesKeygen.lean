-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedPieces.Types
import Rust.RimeEarnedPieces.Funs.PiecesCheck
import Rust.RimeEarnedPieces.Funs.PiecesDescribe
import Rust.RimeEarnedPieces.Funs.PiecesLoad
import Rust.RimeEarnedPieces.Funs.PiecesRecord
import Rust.RimeEarnedPieces.Funs.PiecesTranscript
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::mark]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.mark
  (self : pieces.keygen.KeyGen) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 109#u8, 97#u8, 114#u8, 107#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice self.pledge)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ self.run.round ]))
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.public 64#usize f2

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Pending}::mark]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Pending.mark
  (self : pieces.keygen.Pending) : Result (Array Std.U8 64#usize) := do
  pieces.keygen.KeyGen.mark self.run

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Pending}::release]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Pending.release
  (self : pieces.keygen.Pending) :
  Result (pieces.keygen.KeyGen × (alloc.vec.Vec Std.U8))
  := do
  let v := self.message
  let s := alloc.vec.Vec.deref v
  let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  ok (self.run, message)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Certified}::gid]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Certified.impl.gid
  (self : pieces.keygen.Certified) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Certified}::mark]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Certified.impl.mark
  (self : pieces.keygen.Certified) : Result (Array Std.U8 64#usize) := do
  ok self.mark

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Certified}::store]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Certified.impl.store
  (self : pieces.keygen.Certified) : Result (Slice Std.U8) := do
  let v := self.store
  ok (alloc.vec.Vec.deref v)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Certified}::release]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Certified.release
  (self : pieces.keygen.Certified) : Result (alloc.vec.Vec Std.U8) := do
  let v := self.message
  let s := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [rime_earned::pieces::keygen::half]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.half
  (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize b «at»
  let i1 ← lift (core.convert.num.FromU64U8.from i)
  let i2 ← «at» + 1#usize
  let i3 ← Slice.index_usize b i2
  let i4 ← lift (core.convert.num.FromU64U8.from i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i1 ||| i5)
  let i7 ← «at» + 2#usize
  let i8 ← Slice.index_usize b i7
  let i9 ← lift (core.convert.num.FromU64U8.from i8)
  let i10 ← i9 <<< 16#i32
  let low ← lift (i6 ||| i10)
  let i11 ← «at» + 3#usize
  let i12 ← Slice.index_usize b i11
  let i13 ← lift (core.convert.num.FromU64U8.from i12)
  let i14 ← i13 <<< 24#i32
  let i15 ← lift (low ||| i14)
  let i16 ← «at» + 4#usize
  let i17 ← Slice.index_usize b i16
  let i18 ← lift (core.convert.num.FromU64U8.from i17)
  let i19 ← i18 <<< 32#i32
  ok (i15 ||| i19)

/-- [rime_earned::pieces::keygen::add_mask]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.add_mask_loop.body
  (b : Slice Std.U8) (up : Bool) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← 10#usize * p
    let i1 ← i + 5#usize
    let i2 ← pieces.keygen.half b i1
    let i3 ← mldsa.ring.reduce i2
    let high ← lift (core.convert.num.FromU64U32.from i3)
    let i4 ← 10#usize * p
    let i5 ← pieces.keygen.half b i4
    let i6 ← 1#u64 <<< 40#i32
    let i7 ← i6 % 8380417#u64
    let i8 ← lift (core.num.U64.wrapping_mul high i7)
    let i9 ← lift (core.num.U64.wrapping_add i5 i8)
    let m ← mldsa.ring.reduce i9
    let i10 ← p / 256#usize
    let i11 ← p % 256#usize
    let a ← Slice.index_usize z i10
    let x ← Array.index_usize a i11
    let i12 ← if up
              then mldsa.ring.add x m
              else mldsa.ring.sub x m
    let i13 ← p / 256#usize
    let i14 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize z i13
    let a2 ← Array.update a1 i14 i12
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_earned::pieces::keygen::add_mask]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => pieces.keygen.add_mask_loop.body b up iter1 z1)
    (iter, z)

/-- [rime_earned::pieces::keygen::add_mask]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.add_mask
  (b : Slice Std.U8) (up : Bool) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  pieces.keygen.add_mask_loop { start := 0#usize, «end» := i1 } b up z

/-- [rime_earned::pieces::keygen::image]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.image_loop0.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (s : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let a ← Slice.index_usize x l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) s l
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::pieces::keygen::image]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.image_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (s : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, s1) => pieces.keygen.image_loop0.body x iter1 s1)
    (iter, s)

/-- [rime_earned::pieces::keygen::image]: loop body 1:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.image_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v1 l
    let i1 ← i + l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i1
    let a2 ← mldsa.ring.add_assign a a1
    let v2 := index_mut_back a2
    ok (cont (iter1, v2))

/-- [rime_earned::pieces::keygen::image]: loop 1:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.image_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v2) => pieces.keygen.image_loop1.body i v iter1 v2)
    (iter, v1)

/-- [rime_earned::pieces::keygen::image]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.image
  (a : mldsa.ring.Matrix) (x : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let i := Slice.len x
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 i
  let s ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a2 := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a2 a.k
  let t ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i1 := Slice.len x
  let s1 ← pieces.keygen.image_loop0 { start := 0#usize, «end» := i1 } x s
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U32 256#usize)) s1 { «end» := a.l }
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
  let s4 ← mldsa.ring.Matrix.times a s2 s3
  let v2 := deref_mut_back s4
  let v3 ←
    pieces.keygen.image_loop1 { start := 0#usize, «end» := a.k } a.l s1 v2
  ok v3

/-- [rime_earned::pieces::keygen::put_image]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.put_image_loop.body
  (t : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize t l
    let i ← 736#usize * l
    let out1 ← mldsa.encode.pack a 23#u32 out i
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::keygen::put_image]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.put_image_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.keygen.put_image_loop.body t iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::keygen::put_image]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.put_image
  (t : Slice (Array Std.U32 256#usize)) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len t
  pieces.keygen.put_image_loop { start := 0#usize, «end» := i } t out

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::draw]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.draw
  (self : pieces.keygen.KeyGen) («name» : Slice Std.U8) (x : Std.U64) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := self.root
  let w ← pieces.ramp.draw a «name» x 32#usize
  let s := alloc.vec.Vec.deref w
  capped.wipe.cut 32#usize s 0#usize

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::pair]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.pair
  (self : pieces.keygen.KeyGen) (j : Std.U16) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let v := self.pairs
  let s := alloc.vec.Vec.deref v
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let i2 ← 32#usize * i1
  capped.wipe.cut 32#usize s i2

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::deals]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.deals
  (self : pieces.keygen.KeyGen) (a : Std.Usize) : Result Bool := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.held a
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.run.holders i
  let i2 ← pieces.family.least i1
  ok (i2 = self.i)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::entry]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.entry
  (self : pieces.keygen.KeyGen) (body : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
    × pieces.keygen.KeyGen)
  := do
  let s := alloc.vec.Vec.deref body
  ct.open_slice core.marker.CopyU8 s
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) body
  let a := self.seed
  let s1 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8, 116#u8, 121#u8
        ]))
  let id ← pieces.ramp.sub_seed a s1
  let a1 ← pieces.transcript.Transcript.over self.run
  let s2 := alloc.vec.Vec.deref w
  let signed ← pieces.labels.entry self.run.d.did a1 self.run.round self.i s2
  let s3 ← lift (Array.to_slice signed)
  let s4 ←
    lift (Array.to_slice (Array.make 3#usize [ 115#u8, 105#u8, 103#u8 ]))
  let i ← lift (core.convert.num.FromU64U8.from self.run.round)
  let w1 ← pieces.keygen.KeyGen.draw { self with mine := w } s4 i
  let o ← capped.ext.sign id pieces.describe.CONTEXT s3 w1
  match o with
  | none => ok (core.result.Result.Err Abort.Nobody, { self with mine := w })
  | some sig =>
    let sig1 ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) sig
    let s5 := alloc.vec.Vec.deref w
    let s6 := alloc.vec.Vec.deref sig1
    let v ← pack.join s5 s6
    let w2 ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    ok (core.result.Result.Ok w2, { self with mine := w })

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::draw_seeds]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.draw_seeds_loop.body
  (t : pieces.transcript.Transcript)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize)) (i : Std.U16)
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w6)
  | some a1 =>
    let b ←
      pieces.keygen.KeyGen.deals
        {
          run := t,
          seed := w,
          i,
          root := w1,
          pairs := w2,
          held := v,
          seeds := w6,
          opening := w3,
          mine := w4,
          pledge := a,
          guard := w5
        } a1
    if b
    then
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ 115#u8, 101#u8, 101#u8, 100#u8 ]))
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          a1
      let i2 ← lift (UScalar.cast .U64 i1)
      let x ←
        pieces.keygen.KeyGen.draw
          {
            run := t,
            seed := w,
            i,
            root := w1,
            pairs := w2,
            held := v,
            seeds := w6,
            opening := w3,
            mine := w4,
            pledge := a,
            guard := w5
          } s i2
      let i3 ← 32#usize * a1
      let i4 ← 32#usize * a1
      let i5 ← i4 + 32#usize
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) w6 { start := i3, «end» := i5 }
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x ()
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let v1 := index_mut_back s3
      ok (cont (iter1, v1))
    else ok (cont (iter1, w6))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::draw_seeds]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.draw_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (t : pieces.transcript.Transcript)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize)) (i : Std.U16)
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w7) => pieces.keygen.KeyGen.draw_seeds_loop.body t w i w1 w2 v
      w4 w5 a w6 iter1 w7)
    (iter, w3)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::draw_seeds]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.draw_seeds
  (self : pieces.keygen.KeyGen) : Result pieces.keygen.KeyGen := do
  let i := alloc.vec.Vec.len self.held
  let w ←
    pieces.keygen.KeyGen.draw_seeds_loop { start := 0#usize, «end» := i }
      self.run self.seed self.i self.root self.pairs self.held self.seeds
      self.opening self.mine self.pledge self.guard
  ok { self with seeds := w }

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::encapsulate]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.encapsulate_loop.body
  (d : pieces.describe.Description) (v : alloc.vec.Vec Std.U64) (i : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (v4 : alloc.vec.Vec Std.Usize)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a6 : Array Std.U8 64#usize)
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.U16)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (cts : alloc.vec.Vec Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (w6, cts))
  | some j =>
    if j != i1
    then
      let s ← pieces.describe.Description.kem d j
      let s1 ←
        lift (Array.to_slice
          (Array.make 9#usize [
            107#u8, 101#u8, 109#u8, 45#u8, 99#u8, 111#u8, 105#u8, 110#u8,
            115#u8
            ]))
      let i2 ← lift (core.convert.num.FromU64U16.from j)
      let w7 ←
        pieces.keygen.KeyGen.draw
          {
            run :=
              {
                d,
                holders := v,
                round := i,
                view := a,
                first := a1,
                fourth := a2,
                pledges := v1,
                commitments := v2,
                salt := a3,
                rho := a4,
                record := v3,
                kid := a5
              },
            seed := w,
            i := i1,
            root := w1,
            pairs := w6,
            held := v4,
            seeds := w2,
            opening := w3,
            mine := w4,
            pledge := a6,
            guard := w5
          } s1 i2
      let (ct1, key) ← capped.ext.encaps s w7
      let i3 ← lift (core.convert.num.FromUsizeU16.from j)
      let i4 ← i3 - 1#usize
      let «at» ← 32#usize * i4
      let i5 ← «at» + 32#usize
      let (s2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) w6 { start := «at», «end» := i5 }
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key ()
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
      let s5 := alloc.vec.Vec.deref ct1
      let cts1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cts s5
      let v5 := index_mut_back s4
      ok (cont (iter1, v5, cts1))
    else ok (cont (iter1, w6, cts))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::encapsulate]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.encapsulate_loop
  (iter : core.ops.range.Range Std.U16) (d : pieces.describe.Description)
  (v : alloc.vec.Vec Std.U64) (i : Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a6 : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize)) (cts : alloc.vec.Vec Std.U8)
  :
  Result ((capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w7, cts1) => pieces.keygen.KeyGen.encapsulate_loop.body d v i
      a a1 a2 v1 v2 a3 a4 v3 a5 w i1 w1 v4 w3 w4 w5 a6 w6 iter1 w7 cts1)
    (iter, w2, cts)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::encapsulate]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.encapsulate
  (self : pieces.keygen.KeyGen) :
  Result ((alloc.vec.Vec Std.U8) × pieces.keygen.KeyGen)
  := do
  let i ← pieces.describe.Description.n self.run.d
  let i1 ← i + 1#u16
  let (w, cts) ←
    pieces.keygen.KeyGen.encapsulate_loop { start := 1#u16, «end» := i1 }
      self.run.d self.run.holders self.run.round self.run.view self.run.first
      self.run.fourth self.run.pledges self.run.commitments self.run.salt
      self.run.rho self.run.record self.run.kid self.seed self.i self.root
      self.pairs self.held self.seeds self.opening self.mine self.pledge
      self.guard (alloc.vec.Vec.new Std.U8)
  ok (cts, { self with pairs := w })

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::lists]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.lists_loop0.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v a
    let a1 ← lift (core.num.U64.to_le_bytes i)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::lists]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.lists_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.keygen.KeyGen.lists_loop0.body v iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::lists]: loop body 1:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.lists_loop1.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v a
    let i1 ← lift (UScalar.cast .U64 i)
    let a1 ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::lists]: loop 1:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.lists_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.keygen.KeyGen.lists_loop1.body v iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::lists]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.lists
  (self : pieces.keygen.KeyGen) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.run.holders
  let out ←
    pieces.keygen.KeyGen.lists_loop0 { start := 0#usize, «end» := i }
      self.run.holders (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len self.held
  pieces.keygen.KeyGen.lists_loop1 { start := 0#usize, «end» := i1 } 
    self.held out

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::waiting]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.waiting
  (self : pieces.keygen.KeyGen) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 117#u8, 97#u8, 114#u8, 100#u8 ]))
  let f ← frame.h s
  let a := self.seed
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 self.i
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ self.run.round ]))
  let f3 ← frame.Framed.part f2 s2
  let s3 ← lift (Array.to_slice self.pledge)
  let x ← frame.Framed.part f3 s3
  let s4 ← lift (Array.to_slice self.run.d.did)
  let f4 ← frame.Framed.part x s4
  let s5 ← lift (Array.to_slice self.run.view)
  let f5 ← frame.Framed.part f4 s5
  let s6 ← lift (Array.to_slice self.run.first)
  let f6 ← frame.Framed.part f5 s6
  let s7 ← lift (Array.to_slice self.run.fourth)
  let x1 ← frame.Framed.part f6 s7
  let s8 ← lift (Array.to_slice self.run.salt)
  let f7 ← frame.Framed.part x1 s8
  let s9 ← lift (Array.to_slice self.run.rho)
  let f8 ← frame.Framed.part f7 s9
  let v ← params.Row.record self.run.d.row
  let s10 := alloc.vec.Vec.deref v
  let x2 ← frame.Framed.part f8 s10
  let v1 ← pieces.keygen.KeyGen.lists self
  let s11 := alloc.vec.Vec.deref v1
  let f9 ← frame.Framed.part x2 s11
  let v2 := self.pairs
  let s12 := alloc.vec.Vec.deref v2
  let f10 ← frame.Framed.part f9 s12
  let v3 := self.seeds
  let s13 := alloc.vec.Vec.deref v3
  let f11 ← frame.Framed.part f10 s13
  frame.Framed.secret 32#usize f11

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::start]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.start
  (seed : Array Std.U8 64#usize) (description : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result pieces.keygen.Pending Abort)
  := do
  let r ← pieces.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← pieces.describe.Description.party_of val seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice fresh)
      let s1 ← lift (Array.to_slice a)
      let b ← capped.wipe.same s s1
      if b
      then ok (core.result.Result.Err Abort.Refused)
      else
        let run ← pieces.transcript.Transcript.new val
        let s2 := alloc.vec.Vec.deref run.holders
        let i ← pieces.sets.one val1
        let held ← pieces.sets.holding s2 i
        let s3 ← lift (Array.to_slice seed)
        let w ← capped.wipe.cut 64#usize s3 0#usize
        let w1 ← pieces.ramp.run seed run.d.did fresh
        let i1 ← 32#usize * run.d.row.n
        let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
        let w2 ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
        let i2 := alloc.vec.Vec.len held
        let i3 ← 32#usize * i2
        let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
        let w3 ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
        let w4 ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U8)
        let w5 ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U8)
        let a1 := Array.repeat 64#usize 0#u8
        let a2 := Array.repeat 32#usize 0#u8
        let w6 ←
          capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
        let s4 ←
          pieces.keygen.KeyGen.draw_seeds
            {
              run,
              seed := w,
              i := val1,
              root := w1,
              pairs := w2,
              held,
              seeds := w3,
              opening := w4,
              mine := w5,
              pledge := a1,
              guard := w6
            }
        let (cts, s5) ← pieces.keygen.KeyGen.encapsulate s4
        let s6 := alloc.vec.Vec.deref cts
        ct.open_slice core.marker.CopyU8 s6
        let s7 := alloc.vec.Vec.deref cts
        let s8 ←
          lift (Array.to_slice
            (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
        let w7 ← pieces.keygen.KeyGen.draw s5 s8 0#u64
        let s9 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w7 ()
        let pledge ← pieces.ramp.coin_commitment s5.run.d.did val1 s7 s9
        let s10 ← lift (Array.to_slice pledge)
        let s11 := alloc.vec.Vec.deref cts
        let v2 ← pack.join s10 s11
        let (r2, s12) ← pieces.keygen.KeyGen.entry s5 v2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let v3 := s12.mine
          let s13 := alloc.vec.Vec.deref v3
          let a3 ← pack.digest_at s13 0#usize
          let w8 ← pieces.keygen.KeyGen.waiting { s12 with pledge := a3 }
          ok (core.result.Result.Ok
            { run := { s12 with pledge := a3, guard := w8 }, message := val2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pieces.keygen.Pending (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pieces.keygen.Pending (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.keygen.Pending (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::guarded]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.guarded
  (self : pieces.keygen.KeyGen) : Result (core.result.Result Unit Abort) := do
  let w ← pieces.keygen.KeyGen.waiting self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a := self.guard
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let b ← capped.wipe.same s s1
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::pair_key]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.pair_key
  (self : pieces.keygen.KeyGen) (dz : Array Std.U8 64#usize) (j : Std.U16)
  (body : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from self.i)
  let i1 ← i - 1#usize
  let i2 ← lift (core.convert.num.FromUsizeBool.from (j < self.i))
  let i3 ← i1 - i2
  let i4 ← capped.ext.KEM * i3
  let «at» ← 64#usize + i4
  let i5 ← «at» + capped.ext.KEM
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) body { start := «at», «end» := i5 }
  let theirs ← capped.ext.decaps dz s
  let ours ← pieces.keygen.KeyGen.pair self j
  if self.i < j
  then pieces.labels.pair self.run.d.did self.run.first self.i j ours theirs
  else pieces.labels.pair self.run.d.did self.run.first j self.i theirs ours

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::take_pairs]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.take_pairs_loop.body
  (d : pieces.describe.Description) (v : alloc.vec.Vec Std.U64) (i : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize) (i1 : Std.U16)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (v4 : alloc.vec.Vec Std.Usize)
  (w1 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.U16)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (dz : capped.wipe.Wiped (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (Array Std.U8 64#usize)))
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done w5)
  | some j =>
    if j != i1
    then
      let i2 ← lift (core.convert.num.FromUsizeU16.from j)
      let i3 ← i2 - 1#usize
      let e ← Slice.index_usize entries i3
      let s := alloc.vec.Vec.deref e.body
      let key ←
        pieces.keygen.KeyGen.pair_key
          {
            run :=
              {
                d,
                holders := v,
                round := i,
                view := a,
                first := a1,
                fourth := a2,
                pledges := v1,
                commitments := v2,
                salt := a3,
                rho := a4,
                record := v3,
                kid := a5
              },
            seed := a6,
            i := i1,
            root := w,
            pairs := w5,
            held := v4,
            seeds := w1,
            opening := w2,
            mine := w3,
            pledge := a7,
            guard := w4
          } dz j s
      let i4 ← lift (core.convert.num.FromUsizeU16.from j)
      let «at» ← i4 - 1#usize
      let i5 ← 32#usize * «at»
      let i6 ← 32#usize * «at»
      let i7 ← i6 + 32#usize
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) w5 { start := i5, «end» := i7 }
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key ()
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let v5 := index_mut_back s3
      ok (cont (iter1, v5, dz))
    else ok (cont (iter1, w5, dz))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::take_pairs]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.take_pairs_loop
  (iter : core.ops.range.Range Std.U16) (d : pieces.describe.Description)
  (v : alloc.vec.Vec Std.U64) (i : Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize) (i1 : Std.U16)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec Std.Usize)
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (entries : Slice pieces.transcript.Entry)
  (dz : capped.wipe.Wiped (Array Std.U8 64#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w6, dz1) => pieces.keygen.KeyGen.take_pairs_loop.body d v i a
      a1 a2 v1 v2 a3 a4 v3 a5 a6 i1 w v4 w2 w3 w4 a7 w5 entries iter1 w6 dz1)
    (iter, w1, dz)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::take_pairs]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.take_pairs
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry) :
  Result pieces.keygen.KeyGen
  := do
  let a := self.seed
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
  let dz ← pieces.ramp.sub_seed64 a s
  let i ← pieces.describe.Description.n self.run.d
  let i1 ← i + 1#u16
  let w ←
    pieces.keygen.KeyGen.take_pairs_loop { start := 1#u16, «end» := i1 }
      self.run.d self.run.holders self.run.round self.run.view self.run.first
      self.run.fourth self.run.pledges self.run.commitments self.run.salt
      self.run.rho self.run.record self.run.kid a self.i self.root self.pairs
      self.held self.seeds self.opening self.mine self.pledge self.guard
      entries dz
  ok { self with pairs := w }

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::seal_for]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.seal_for_loop.body
  (v : alloc.vec.Vec Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  (key : capped.wipe.Wiped (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × (capped.wipe.Wiped
    (Array Std.U8 32#usize))) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let x ← pieces.ramp.seal key i
    let s := alloc.vec.Vec.deref v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let i2 ← pieces.family.place_in s i1
    let «at» ← 32#usize * i2
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x ()
    let i3 ← «at» + 32#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) w
        { start := «at», «end» := i3 }
    let s3 ← capped.wipe.xor s1 s2
    let a1 := index_mut_back s3
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
    ok (cont (iter1, w, out1, key))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::seal_for]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.seal_for_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  (places : alloc.vec.Vec Std.Usize)
  (key : capped.wipe.Wiped (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w1, out1, key1) => pieces.keygen.KeyGen.seal_for_loop.body v
      places iter1 w1 out1 key1)
    (iter, w, out, key)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::seal_for]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.seal_for
  (self : pieces.keygen.KeyGen) (l : Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.run.holders
  let places ← pieces.family.dealt s self.i l
  let key ← pieces.keygen.KeyGen.pair self l
  let i := alloc.vec.Vec.len places
  pieces.keygen.KeyGen.seal_for_loop { start := 0#usize, «end» := i } 
    self.held self.seeds out places key

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::second]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.second_loop.body
  (d : pieces.describe.Description) (v : alloc.vec.Vec Std.U64) (i : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a6 : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      pieces.keygen.KeyGen.seal_for
        {
          run :=
            {
              d,
              holders := v,
              round := i,
              view := a,
              first := a1,
              fourth := a2,
              pledges := v1,
              commitments := v2,
              salt := a3,
              rho := a4,
              record := v3,
              kid := a5
            },
          seed := w,
          i := i1,
          root := w1,
          pairs := w2,
          held := v4,
          seeds := w3,
          opening := w4,
          mine := w5,
          pledge := a6,
          guard := w6
        } l out
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::second]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.second_loop
  (iter : core.ops.range.Range Std.U16) (d : pieces.describe.Description)
  (v : alloc.vec.Vec Std.U64) (i : Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a6 : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.keygen.KeyGen.second_loop.body d v i a a1 a2
      v1 v2 a3 a4 v3 a5 w i1 w1 w2 v4 w3 w4 w5 a6 w6 iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::second]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.second
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry) :
  Result ((alloc.vec.Vec Std.U8) × pieces.keygen.KeyGen)
  := do
  let self1 ← pieces.keygen.KeyGen.take_pairs self entries
  let i ← pieces.transcript.Transcript.sent self1.run self1.i
  let i1 ← 32#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← pieces.describe.Description.n self1.run.d
  let i3 ← i2 + 1#u16
  let out1 ←
    pieces.keygen.KeyGen.second_loop { start := 1#u16, «end» := i3 }
      self1.run.d self1.run.holders self1.run.round self1.run.view
      self1.run.first self1.run.fourth self1.run.pledges self1.run.commitments
      self1.run.salt self1.run.rho self1.run.record self1.run.kid self1.seed
      self1.i self1.root self1.pairs self1.held self1.seeds self1.opening
      self1.mine self1.pledge self1.guard out
  ok (out1, self1)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::unseal_from]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.unseal_from_loop.body
  (v : alloc.vec.Vec Std.Usize) (body : Slice Std.U8)
  (places : alloc.vec.Vec Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (key : capped.wipe.Wiped (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (Array Std.U8 32#usize)))
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let x ← pieces.ramp.seal key i
    let s := alloc.vec.Vec.deref v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let i2 ← pieces.family.place_in s i1
    let «at» ← 32#usize * i2
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x ()
    let i3 ← «from» + a
    let i4 ← 32#usize * i3
    let i5 ← «from» + a
    let i6 ← i5 + 1#usize
    let i7 ← 32#usize * i6
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i4, «end» := i7 }
    let s3 ← capped.wipe.xor s1 s2
    let i8 ← «at» + 32#usize
    let (s4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) w { start := «at», «end» := i8 }
    let a1 := index_mut_back s3
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
    let v1 := index_mut_back1 s6
    ok (cont (iter1, v1, key))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::unseal_from]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.unseal_from_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (body : Slice Std.U8)
  (places : alloc.vec.Vec Std.Usize)
  (key : capped.wipe.Wiped (Array Std.U8 32#usize)) («from» : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w1, key1) => pieces.keygen.KeyGen.unseal_from_loop.body v body
      places «from» iter1 w1 key1)
    (iter, w, key)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::unseal_from]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.unseal_from
  (self : pieces.keygen.KeyGen) (j : Std.U16) (body : Slice Std.U8) :
  Result pieces.keygen.KeyGen
  := do
  let s := alloc.vec.Vec.deref self.run.holders
  let places ← pieces.family.dealt s j self.i
  let key ← pieces.keygen.KeyGen.pair self j
  let «from» ← pieces.transcript.Transcript.sent_below self.run j self.i
  let i := alloc.vec.Vec.len places
  let w ←
    pieces.keygen.KeyGen.unseal_from_loop { start := 0#usize, «end» := i }
      self.held self.seeds body places key «from»
  ok { self with seeds := w }

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::digests]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.digests_loop.body
  (v : alloc.vec.Vec Std.Usize) (run : pieces.transcript.Transcript)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← 32#usize * a
    let i1 ← 32#usize * a
    let i2 ← i1 + 32#usize
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) w
        { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v a
    let a1 ← pieces.labels.seed_digest run.d.did run.first i3 seed
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, w, out1))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::digests]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.digests_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (run : pieces.transcript.Transcript) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w1, out1) => pieces.keygen.KeyGen.digests_loop.body v run
      iter1 w1 out1)
    (iter, w, out)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::digests]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.digests
  (self : pieces.keygen.KeyGen) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.held
  let i1 ← 64#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self.held
  pieces.keygen.KeyGen.digests_loop { start := 0#usize, «end» := i2 } 
    self.held self.seeds self.run out

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::third]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.third_loop.body
  (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.U16) (self : pieces.keygen.KeyGen) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × pieces.keygen.KeyGen)
    pieces.keygen.KeyGen)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 ← i - 1#usize
    let e ← Slice.index_usize entries i1
    let s := alloc.vec.Vec.deref e.body
    let self1 ← pieces.keygen.KeyGen.unseal_from self j s
    ok (cont (iter1, self1))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::third]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.third_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.keygen.KeyGen)
  (entries : Slice pieces.transcript.Entry) :
  Result pieces.keygen.KeyGen
  := do
  loop
    (fun (iter1, self1) => pieces.keygen.KeyGen.third_loop.body entries iter1
      self1)
    (iter, self)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::third]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.third
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry) :
  Result ((alloc.vec.Vec Std.U8) × pieces.keygen.KeyGen)
  := do
  let self1 ←
    pieces.keygen.KeyGen.third_loop { start := 1#u16, «end» := self.i } self
      entries
  let v ← pieces.keygen.KeyGen.digests self1
  ok (v, self1)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::agrees]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.agrees_loop.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize) (l : Std.U16)
  (own : Slice Std.U8) (theirs : Slice Std.U8) (held : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        a
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let b ← pieces.sets.has i1 l
    if b
    then
      let s := alloc.vec.Vec.deref held
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 a
      let i3 ← pieces.family.place_in s i2
      let «at» ← 64#usize * i3
      let i4 ← 64#usize * a
      let i5 ← 64#usize * a
      let i6 ← i5 + 64#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) own
          { start := i4, «end» := i6 }
      let i7 ← «at» + 64#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) theirs
          { start := «at», «end» := i7 }
      let b1 ← capped.wipe.same s1 s2
      ok (cont (iter1, fine && b1))
    else ok (cont (iter1, fine))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::agrees]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.agrees_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (l : Std.U16) (own : Slice Std.U8)
  (theirs : Slice Std.U8) (held : alloc.vec.Vec Std.Usize) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.keygen.KeyGen.agrees_loop.body v v1 l own
      theirs held iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::agrees]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.agrees
  (self : pieces.keygen.KeyGen) (l : Std.U16) (own : Slice Std.U8)
  (theirs : Slice Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.run.holders
  let i ← pieces.sets.one l
  let held ← pieces.sets.holding s i
  let i1 := alloc.vec.Vec.len self.held
  pieces.keygen.KeyGen.agrees_loop { start := 0#usize, «end» := i1 }
    self.run.holders self.held l own theirs held true

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::all_agree]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.all_agree_loop.body
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let i2 ← lift (core.convert.num.FromUsizeU16.from self.i)
    let i3 ← i2 - 1#usize
    let e ← Slice.index_usize entries i3
    let s := alloc.vec.Vec.deref e.body
    let e1 ← Slice.index_usize entries a
    let s1 := alloc.vec.Vec.deref e1.body
    let b ← pieces.keygen.KeyGen.agrees self i1 s s1
    ok (cont (iter1, fine && b))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::all_agree]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.all_agree_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.keygen.KeyGen)
  (entries : Slice pieces.transcript.Entry) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.keygen.KeyGen.all_agree_loop.body self
      entries iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::all_agree]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.all_agree
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry) :
  Result Bool
  := do
  let i := Slice.len entries
  pieces.keygen.KeyGen.all_agree_loop { start := 0#usize, «end» := i } self
    entries true

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::fourth]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.fourth
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ← pieces.keygen.KeyGen.all_agree self entries
  if b
  then
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
    let w ← pieces.keygen.KeyGen.draw self s 0#u64
    let s1 ← lift (Array.to_slice w)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::add_dealt]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.add_dealt_loop.body
  (v : alloc.vec.Vec Std.U8) (row : params.Row) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U64) (i : Std.U8) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 32#usize) (v4 : alloc.vec.Vec Std.U8)
  (a6 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (w5 : capped.wipe.Wiped (Array Std.U8 32#usize)) (row1 : params.Row)
  (shape : gauss.Shape) (iter : core.ops.range.Range Std.Usize)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (sum : Slice (Array Std.I32 256#usize)) (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (Slice (Array Std.I32 256#usize)) × Bool ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))) (Bool ×
    (Slice (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, sum))
  | some a8 =>
    let b ←
      pieces.keygen.KeyGen.deals
        {
          run :=
            {
              d := { bytes := v, row, did := a },
              holders := v1,
              round := i,
              view := a1,
              first := a2,
              fourth := a3,
              pledges := v2,
              commitments := v3,
              salt := a4,
              rho := a5,
              record := v4,
              kid := a6
            },
          seed := w,
          i := i1,
          root := w1,
          pairs := w2,
          held := v5,
          seeds := w6,
          opening := w3,
          mine := w4,
          pledge := a7,
          guard := w5
        } a8
    if b
    then
      let i2 ← 32#usize * a8
      let i3 ← 32#usize * a8
      let i4 ← i3 + 32#usize
      let seed ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          w6 { start := i2, «end» := i4 }
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v5 a8
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let (b1, s1) ← pieces.shares.piece row1 shape seed a4 i5 s
      let v6 := deref_mut_back s1
      let s2 := alloc.vec.Vec.deref v6
      let sum1 ← pieces.shares.add_whole sum s2
      ok (cont (iter1, w6, sum1, good && b1, v6))
    else ok (cont (iter1, w6, sum, good, x))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::add_dealt]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.add_dealt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (row : params.Row) (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U64)
  (i : Std.U8) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 32#usize) (v4 : alloc.vec.Vec Std.U8)
  (a6 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (sum : Slice (Array Std.I32 256#usize)) (row1 : params.Row)
  (shape : gauss.Shape) (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, w7, sum1, good1, x1) =>
      pieces.keygen.KeyGen.add_dealt_loop.body v row a v1 i a1 a2 a3 v2 v3 a4
      a5 v4 a6 w i1 w1 w2 v5 w4 w5 a7 w6 row1 shape iter1 w7 sum1 good1 x1)
    (iter, w3, sum, good, x)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::add_dealt]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.add_dealt
  (self : pieces.keygen.KeyGen) (sum : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let shape ← pieces.shares.piece_shape self.run.d.row
  let a := Array.repeat 256#usize 0#i32
  let i := Slice.len sum
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := alloc.vec.Vec.len self.held
  pieces.keygen.KeyGen.add_dealt_loop { start := 0#usize, «end» := i1 }
    self.run.d.bytes self.run.d.row self.run.d.did self.run.holders
    self.run.round self.run.view self.run.first self.run.fourth
    self.run.pledges self.run.commitments self.run.salt self.run.rho
    self.run.record self.run.kid self.seed self.i self.root self.pairs
    self.held self.seeds self.opening self.mine self.pledge self.guard sum
    self.run.d.row shape true x

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::add_masks]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.KeyGen.add_masks_loop.body
  (d : pieces.describe.Description) (v : alloc.vec.Vec Std.U64) (i : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a6 : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.U16) (t : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done t)
  | some j =>
    if j != i1
    then
      let w7 ←
        pieces.keygen.KeyGen.pair
          {
            run :=
              {
                d,
                holders := v,
                round := i,
                view := a,
                first := a1,
                fourth := a2,
                pledges := v1,
                commitments := v2,
                salt := a3,
                rho := a4,
                record := v3,
                kid := a5
              },
            seed := w,
            i := i1,
            root := w1,
            pairs := w2,
            held := v4,
            seeds := w3,
            opening := w4,
            mine := w5,
            pledge := a6,
            guard := w6
          } j
      let i2 := Slice.len t
      let i3 ← 2560#usize * i2
      let mask ← pieces.ramp.keygen_mask w7 a3 i3
      let s := alloc.vec.Vec.deref mask
      let t1 ← pieces.keygen.add_mask s (i1 < j) t
      ok (cont (iter1, t1))
    else ok (cont (iter1, t))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::add_masks]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.KeyGen.add_masks_loop
  (iter : core.ops.range.Range Std.U16) (d : pieces.describe.Description)
  (v : alloc.vec.Vec Std.U64) (i : Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (v3 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (i1 : Std.U16) (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec Std.Usize)
  (w3 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (a6 : Array Std.U8 64#usize)
  (w6 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (t : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => pieces.keygen.KeyGen.add_masks_loop.body d v i a a1 a2
      v1 v2 a3 a4 v3 a5 w i1 w1 w2 v4 w3 w4 w5 a6 w6 iter1 t1)
    (iter, t)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::add_masks]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.add_masks
  (self : pieces.keygen.KeyGen) (t : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i ← pieces.describe.Description.n self.run.d
  let i1 ← i + 1#u16
  pieces.keygen.KeyGen.add_masks_loop { start := 1#u16, «end» := i1 }
    self.run.d self.run.holders self.run.round self.run.view self.run.first
    self.run.fourth self.run.pledges self.run.commitments self.run.salt
    self.run.rho self.run.record self.run.kid self.seed self.i self.root
    self.pairs self.held self.seeds self.opening self.mine self.pledge
    self.guard t

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::fifth]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.fifth
  (self : pieces.keygen.KeyGen) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    pieces.keygen.KeyGen)
  := do
  let len ← pieces.transcript.image_len self.run.d.row
  let a := Array.repeat 256#usize 0#i32
  let i ← params.Row.both self.run.d.row
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let sigma ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sigma)
  let (b, s1) ← pieces.keygen.KeyGen.add_dealt self s
  if b
  then
    let r ← group.matrix self.run.d.row.set self.run.rho
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v1 := deref_mut_back s1
      let s2 := alloc.vec.Vec.deref v1
      let t ← pieces.keygen.image val s2
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut t)
      let s4 ← pieces.keygen.KeyGen.add_masks self s3
      let i1 ← len + 32#usize
      let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
      let opening ←
        capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
      let v3 := deref_mut_back1 s4
      let s5 := alloc.vec.Vec.deref v3
      let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut opening)
      let s7 ← pieces.keygen.put_image s5 s6
      let v4 := deref_mut_back2 s7
      let (s8, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v4 { start := len }
      let s9 ←
        lift (Array.to_slice
          (Array.make 12#usize [
            99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 45#u8, 102#u8,
            114#u8, 101#u8, 115#u8, 104#u8
            ]))
      let w ← pieces.keygen.KeyGen.draw self s9 0#u64
      let s10 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s10
      let v5 := index_mut_back s11
      let s12 := alloc.vec.Vec.deref v5
      let a1 ←
        pieces.ramp.contribution self.run.d.did self.run.fourth self.i s12
      let s13 ← lift (Array.to_slice a1)
      let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s13
      ok (core.result.Result.Ok v6, { self with opening := v5 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self)
  else ok (core.result.Result.Err Abort.Fault, self)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::body]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.body
  (self : pieces.keygen.KeyGen) (entries : Slice pieces.transcript.Entry) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    pieces.keygen.KeyGen)
  := do
  match self.run.round with
  | 2#uscalar =>
    let (v, self1) ← pieces.keygen.KeyGen.second self entries
    ok (core.result.Result.Ok v, self1)
  | 3#uscalar =>
    let (v, self1) ← pieces.keygen.KeyGen.third self entries
    ok (core.result.Result.Ok v, self1)
  | 4#uscalar => let r ← pieces.keygen.KeyGen.fourth self entries
                 ok (r, self)
  | 5#uscalar => pieces.keygen.KeyGen.fifth self
  | 6#uscalar => ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self)
  | _ =>
    let v := self.opening
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v1, self)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::certify]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.certify
  (self : pieces.keygen.KeyGen) (g : group.Group)
  (drawn : Array Std.U8 64#usize) :
  Result (core.result.Result pieces.keygen.Certified Abort)
  := do
  let a := self.seed
  let v := self.seeds
  let s := alloc.vec.Vec.deref v
  let boxed ← pieces.load.close_box a self.i g self.run.first s
  let s1 := alloc.vec.Vec.deref boxed
  let s2 ← lift (Array.to_slice drawn)
  let v1 ← pack.join s1 s2
  let secret ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s3 := alloc.vec.Vec.deref self.run.record
  let s4 ← lift (Array.to_slice self.run.first)
  let v2 ← pack.join s3 s4
  let s5 := alloc.vec.Vec.deref v2
  let s6 := alloc.vec.Vec.deref secret
  let v3 ← pack.join s5 s6
  let store ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
  let mark ← pieces.keygen.KeyGen.mark self
  let (r, _) ← pieces.keygen.KeyGen.entry self (alloc.vec.Vec.new Std.U8)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok { gid := g.gid, mark, store, message := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.keygen.Certified (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::eighth]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.eighth
  (self : pieces.keygen.KeyGen) :
  Result (core.result.Result pieces.keygen.Next Abort)
  := do
  let s := alloc.vec.Vec.deref self.run.record
  let r ← pieces.record.read self.run.d s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := self.seed
    let v := self.seeds
    let s1 := alloc.vec.Vec.deref v
    let r1 ← pieces.shares.Shares.new val self.run.salt self.i a s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (shares, drawn) := val1
      if val.row.nc = 0#u64
      then
        let r2 ← pieces.keygen.KeyGen.certify self val drawn
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (pieces.keygen.Next.Certified val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pieces.keygen.Next (core.convert.FromSame Abort) residual
      else
        let sampled ← pieces.check.Sampled.new val.row val.gid self.i shares
        ok (core.result.Result.Ok (pieces.keygen.Next.Check
          { run := self, g := val, sampled, drawn }))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pieces.keygen.Next (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.keygen.Next (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::heard]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.heard
  (self : pieces.keygen.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec pieces.transcript.Entry) Abort)
  := do
  let r ← pieces.transcript.Transcript.entries self.run b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.i)
    let i1 ← i - 1#usize
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pieces.transcript.Entry) val i1
    let s := alloc.vec.Vec.deref e.body
    let v := self.mine
    let s1 := alloc.vec.Vec.deref v
    let own ← capped.wipe.same s s1
    if own
    then
      let s2 := alloc.vec.Vec.deref val
      let b1 ← pieces.transcript.Transcript.signed self.run s2
      if b1
      then ok (core.result.Result.Ok val)
      else ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec pieces.transcript.Entry) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::sound]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.sound
  (self : pieces.keygen.KeyGen) : Result (core.result.Result Unit Abort) := do
  let v := self.mine
  let s := alloc.vec.Vec.deref v
  let b ← pieces.transcript.Transcript.passes self.run self.i s
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::reply_len]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.reply_len
  (self : pieces.keygen.KeyGen) : Result Std.Usize := do
  pieces.transcript.Transcript.total_len self.run

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::KeyGen}::reply]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.KeyGen.reply
  (self : pieces.keygen.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result pieces.keygen.Next Abort)
  := do
  let r ← pieces.keygen.KeyGen.guarded self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pieces.keygen.KeyGen.sound self
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← pieces.keygen.KeyGen.heard self b
      match r2 with
      | core.result.Result.Ok x =>
        let s := alloc.vec.Vec.deref x
        let (r3, t) ← pieces.transcript.Transcript.close self.run b s
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          if t.round = 8#u8
          then
            let w ← pieces.keygen.KeyGen.waiting { self with run := t }
            pieces.keygen.KeyGen.eighth { self with run := t, guard := w }
          else
            let s1 := alloc.vec.Vec.deref x
            let (r4, self1) ←
              pieces.keygen.KeyGen.body { self with run := t } s1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (r5, self2) ← pieces.keygen.KeyGen.entry self1 val
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let r6 ← pieces.keygen.KeyGen.sound self2
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let w ← pieces.keygen.KeyGen.waiting self2
                  ok (core.result.Result.Ok (pieces.keygen.Next.Round
                    { run := { self2 with guard := w }, message := val1 }))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    pieces.keygen.Next (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  pieces.keygen.Next (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                pieces.keygen.Next (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pieces.keygen.Next (core.convert.FromSame Abort) residual
      | core.result.Result.Err why =>
        ok (core.result.Result.Ok (pieces.keygen.Next.Back self why))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pieces.keygen.Next (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.keygen.Next (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Search}::samples]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Search.samples
  (self : pieces.keygen.Search) : Result Std.U64 := do
  ok self.g.row.nc

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Search}::part]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Search.part
  (self : pieces.keygen.Search) («from» : Std.U64) («to» : Std.U64) :
  Result pieces.check.Tally
  := do
  let i ← pieces.keygen.Search.samples self
  let to1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 «to» i
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 «from» to1
  pieces.check.Sampled.part self.sampled self.g.tables i1 to1

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Search}::finish]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Search.finish
  (self : pieces.keygen.Search) (tallies : alloc.vec.Vec pieces.check.Tally) :
  Result (core.result.Result pieces.keygen.Certified Abort)
  := do
  let r ← pieces.keygen.KeyGen.guarded self.run
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref tallies
    let b ← pieces.check.Sampled.tiled self.sampled s
    if b
    then
      let s1 := alloc.vec.Vec.deref tallies
      let b1 ← pieces.check.Sampled.passes self.sampled s1
      let b2 ← ct.open core.core.marker.CopyBool b1
      if b2
      then let a := self.drawn
           pieces.keygen.KeyGen.certify self.run self.g a
      else ok (core.result.Result.Err Abort.Check)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.keygen.Certified (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::new]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result pieces.keygen.Relay Abort)
  := do
  let r ← pieces.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← pieces.transcript.Transcript.new val
    ok (core.result.Result.Ok { run := t })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pieces.keygen.Relay (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::takes]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Relay.takes
  (self : pieces.keygen.Relay) (j : Std.U16) (entry : Slice Std.U8) :
  Result Bool
  := do
  if j >= 1#u16
  then
    let i ← pieces.describe.Description.n self.run.d
    if j <= i
    then pieces.transcript.Transcript.fits self.run j entry
    else ok false
  else ok false

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::takes_all]: loop body 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.keygen.Relay.takes_all_loop.body
  (self : pieces.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    if fine
    then
      let i ← lift (UScalar.cast .U16 a)
      let i1 ← i + 1#u16
      let v ← Slice.index_usize messages a
      let s := alloc.vec.Vec.deref v
      let fine1 ← pieces.keygen.Relay.takes self i1 s
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::takes_all]: loop 0:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.keygen.Relay.takes_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.keygen.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.keygen.Relay.takes_all_loop.body self
      messages iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::takes_all]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Relay.takes_all
  (self : pieces.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len messages
  pieces.keygen.Relay.takes_all_loop { start := 0#usize, «end» := i } self
    messages true

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::joined]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Relay.joined
  (self : pieces.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len messages
  if i != self.run.d.row.n
  then ok (core.result.Result.Err Abort.Refused)
  else
    let b ← pieces.keygen.Relay.takes_all self messages
    if b
    then let v ← pieces.transcript.concat messages
         ok (core.result.Result.Ok v)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::round]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Relay.round
  (self : pieces.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    pieces.keygen.Relay)
  := do
  if self.run.round > 7#u8
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let r ← pieces.keygen.Relay.joined self messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let r1 ← pieces.transcript.Transcript.entries self.run s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref val
        let s2 := alloc.vec.Vec.deref val1
        let (r2, t) ← pieces.transcript.Transcript.close self.run s1 s2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok val, { run := t })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r3, { run := t })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [rime_earned::pieces::keygen::{rime_earned::pieces::keygen::Relay}::finish]:
    Source: 'rime-earned/src/pieces/keygen.rs' -/
def _root_.rime_earned.pieces.keygen.Relay.finish
  (self : pieces.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result pieces.keygen.Published Abort)
  := do
  if self.run.round != 8#u8
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r ← pieces.keygen.Relay.joined self messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self.run.record
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (core.result.Result.Ok
        { record := v, first := self.run.first, signatures := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pieces.keygen.Published (core.convert.FromSame Abort) residual

end rime_earned
