-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedFixed.Types
import Rust.RimeEarnedFixed.Funs.FixedSetCheck
import Rust.RimeEarnedFixed.Funs.FixedSetDescribe
import Rust.RimeEarnedFixed.Funs.FixedSetRecord
import Rust.RimeEarnedFixed.Funs.FixedSetRecover
import Rust.RimeEarnedFixed.Funs.FixedSetTranscript
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Pending}::mark]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Pending.impl.mark
  (self : fixed_set.keygen.Pending) : Result (Array Std.U8 64#usize) := do
  ok self.mark

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Pending}::release]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Pending.release
  (self : fixed_set.keygen.Pending) :
  Result (fixed_set.keygen.KeyGen × (alloc.vec.Vec Std.U8))
  := do
  let v := self.run.out
  let s := alloc.vec.Vec.deref v
  let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  ok (self.run, message)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Certified}::mark]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Certified.impl.mark
  (self : fixed_set.keygen.Certified) : Result (Array Std.U8 64#usize) := do
  ok self.mark

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Certified}::release]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Certified.release
  (self : fixed_set.keygen.Certified) : Result (alloc.vec.Vec Std.U8) := do
  let v := self.message
  let s := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [rime_earned::fixed_set::keygen::pair_secret]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.pair_secret
  (key : Array Std.U8 32#usize) (view1 : Array Std.U8 64#usize) (i : Std.U16)
  (j : Std.U16) (ct1 : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice key)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice view1)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.word f3 j
  let f5 ← frame.Framed.part f4 ct1
  frame.Framed.secret 64#usize f5

/-- [rime_earned::fixed_set::keygen::tag]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.tag
  (ps : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 116#u8, 97#u8, 103#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice ps)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.public 64#usize f2

/-- [rime_earned::fixed_set::keygen::pair_key]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.pair_key
  (set : mldsa.params.Set) (ps : Array Std.U8 64#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 103#u8, 105#u8, 118#u8, 101#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice ps)
  let f1 ← frame.Framed.part f s1
  let given ← frame.Framed.secret 64#usize f1
  let s2 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 112#u8, 97#u8, 105#u8, 114#u8, 107#u8,
        101#u8, 121#u8
        ]))
  let f2 ← frame.hr set s2
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) given ()
  let f3 ← frame.Framed.part f2 s3
  frame.Framed.secret 32#usize f3

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::row]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.row
  (self : fixed_set.keygen.KeyGen) : Result params.Row := do
  ok self.run.d.row

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::draw]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.draw
  (self : fixed_set.keygen.KeyGen) («name» : Slice Std.U8) :
  Result frame.Framed
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 114#u8, 97#u8, 119#u8 ]))
  let f ← frame.hk s
  let a := self.root
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let a1 ← fixed_set.transcript.Transcript.view self.run
  let s2 ← lift (Array.to_slice a1)
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.part f2 «name»

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::deal]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.deal
  (self : fixed_set.keygen.KeyGen) («name» : Slice Std.U8) (x : Slice Std.U8) :
  Result frame.Framed
  := do
  let r ← fixed_set.keygen.KeyGen.row self
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let f ← frame.hr r.set s
  let a := self.role
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 «name»
  frame.Framed.part f2 x

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::coin]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.coin
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 2#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
  let s1 ← lift (Array.to_slice a)
  let f ← fixed_set.keygen.KeyGen.deal self s s1
  frame.Framed.secret 32#usize f

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::own_root]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.own_root
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 2#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 111#u8, 111#u8, 116#u8 ]))
  let s1 ← lift (Array.to_slice a)
  let f ← fixed_set.keygen.KeyGen.deal self s s1
  frame.Framed.secret 32#usize f

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::set]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.set
  (self : fixed_set.keygen.KeyGen) : Result (alloc.vec.Vec Std.U8) := do
  let r ← fixed_set.keygen.KeyGen.row self
  fixed_set.piece.others r.t self.i

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::piece_seed]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.piece_seed
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 101#u8, 101#u8, 100#u8 ]))
  let v ← fixed_set.keygen.KeyGen.set self
  let s1 := alloc.vec.Vec.deref v
  let f ← fixed_set.keygen.KeyGen.deal self s s1
  frame.Framed.secret 32#usize f

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::put_deal_digests]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.KeyGen.put_deal_digests_loop.body
  (self : fixed_set.keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← fixed_set.transcript.Transcript.deal_digest self.run self.i j
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::put_deal_digests]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.KeyGen.put_deal_digests_loop
  (iter : core.ops.range.Range Std.U16) (self : fixed_set.keygen.KeyGen)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.keygen.KeyGen.put_deal_digests_loop.body
      self iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::put_deal_digests]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.keygen.KeyGen.put_deal_digests
  (self : fixed_set.keygen.KeyGen) (first : Std.U16) («end» : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  fixed_set.keygen.KeyGen.put_deal_digests_loop { start := first, «end» } self
    out

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::first_entry]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.first_entry
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let f ← fixed_set.keygen.KeyGen.draw self s
  let nonce1 ← frame.Framed.public 32#usize f
  let i ← fixed_set.describe.Description.t self.run.d
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← 64#usize * i1
  let i3 ← 96#usize + i2
  let v := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s1 ← lift (Array.to_slice nonce1)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let w ← fixed_set.keygen.KeyGen.coin self
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a ← fixed_set.transcript.Transcript.coin_digest self.run self.i s2
  let s3 ← lift (Array.to_slice a)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s3
  let i4 ← self.i + 1#u16
  let i5 ← fixed_set.describe.Description.t self.run.d
  let i6 ← i5 + 1#u16
  let v3 ← fixed_set.keygen.KeyGen.put_deal_digests self i4 i6 v2
  ok v3

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::mark]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.mark
  (self : fixed_set.keygen.KeyGen) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 109#u8, 97#u8, 114#u8, 107#u8 ]))
  let f ← frame.h s
  let v := self.first
  let s1 := alloc.vec.Vec.deref v
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U8 self.run.round)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let f2 ← frame.Framed.part f1 s2
  let a ← frame.Framed.public 64#usize f2
  ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::waiting]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.waiting
  (self : fixed_set.keygen.KeyGen) :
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
  let f3 ← frame.Framed.word f2 self.run.round
  let a1 := self.root
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let x ← frame.Framed.part f3 s2
  let a2 := self.role
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let f4 ← frame.Framed.part x s3
  let a3 := self.dz
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
  let f5 ← frame.Framed.part f4 s4
  let v := self.lower
  let s5 := alloc.vec.Vec.deref v
  let f6 ← frame.Framed.part f5 s5
  let v1 := self.upper
  let s6 := alloc.vec.Vec.deref v1
  let x1 ← frame.Framed.part f6 s6
  let s7 ← lift (Array.to_slice (Array.make 1#usize [ self.kept ]))
  let f7 ← frame.Framed.part x1 s7
  let v2 := self.first
  let s8 := alloc.vec.Vec.deref v2
  let f8 ← frame.Framed.part f7 s8
  let v3 ← fixed_set.transcript.Transcript.fixed self.run
  let s9 := alloc.vec.Vec.deref v3
  let f9 ← frame.Framed.part f8 s9
  let r ← fixed_set.keygen.KeyGen.row self
  let v4 ← params.Row.record r
  let s10 := alloc.vec.Vec.deref v4
  let x2 ← frame.Framed.part f9 s10
  let v5 := self.mine
  let s11 := alloc.vec.Vec.deref v5
  let f10 ← frame.Framed.part x2 s11
  frame.Framed.secret 32#usize f10

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::guarded]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.guarded
  (self : fixed_set.keygen.KeyGen) :
  Result (core.result.Result Unit Abort)
  := do
  let w ← fixed_set.keygen.KeyGen.waiting self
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

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::hold]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.hold
  (self : fixed_set.keygen.KeyGen) (message : alloc.vec.Vec Std.U8) :
  Result fixed_set.keygen.Pending
  := do
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) message
  let w1 ← fixed_set.keygen.KeyGen.waiting { self with out := w }
  let a ← fixed_set.keygen.KeyGen.mark { self with out := w, guard := w1 }
  ok { mark := a, run := { self with out := w, guard := w1 } }

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::start]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.start
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result fixed_set.keygen.Pending Abort)
  := do
  let r ← fixed_set.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← fixed_set.describe.Description.party_of val seed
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
        let s2 ← lift (Array.to_slice fresh)
        let s3 ← lift (Array.to_slice seed)
        let b1 ← capped.wipe.same s2 s3
        if b1
        then ok (core.result.Result.Err Abort.Refused)
        else
          let s4 ←
            lift (Array.to_slice
              (Array.make 3#usize [ 114#u8, 117#u8, 110#u8 ]))
          let f ← frame.hk s4
          let s5 ← lift (Array.to_slice seed)
          let f1 ← frame.Framed.part f s5
          let s6 ← lift (Array.to_slice val.pid)
          let f2 ← frame.Framed.part f1 s6
          let s7 ← lift (Array.to_slice fresh)
          let f3 ← frame.Framed.part f2 s7
          let w ← frame.Framed.secret 64#usize f3
          let t ← fixed_set.transcript.Transcript.new val
          let s8 ← lift (Array.to_slice seed)
          let w1 ← capped.wipe.cut 32#usize s8 0#usize
          let a1 := Array.repeat 64#usize 0#u8
          let w2 ←
            capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
          let a2 := Array.repeat 64#usize 0#u8
          let w3 ←
            capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
          let w4 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U8)
          let w5 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U8)
          let w6 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U8)
          let w7 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U8)
          let w8 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U8)
          let a3 := Array.repeat 32#usize 0#u8
          let w9 ←
            capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
          let s9 ←
            lift (Array.to_slice
              (Array.make 4#usize [ 114#u8, 111#u8, 108#u8, 101#u8 ]))
          let f4 ←
            fixed_set.keygen.KeyGen.draw
              {
                run := t,
                seed := w1,
                i := val1,
                root := w,
                role := w2,
                dz := w3,
                lower := w4,
                upper := w5,
                kept := 0#u8,
                mine := w6,
                first := w7,
                out := w8,
                guard := w9
              } s9
          let w10 ← frame.Framed.secret 64#usize f4
          let w11 ←
            fixed_set.keygen.KeyGen.first_entry
              {
                run := t,
                seed := w1,
                i := val1,
                root := w,
                role := w10,
                dz := w3,
                lower := w4,
                upper := w5,
                kept := 0#u8,
                mine := w6,
                first := w7,
                out := w8,
                guard := w9
              }
          let s10 := alloc.vec.Vec.deref w11
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s10
          let w12 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
          let s11 := alloc.vec.Vec.deref w11
          let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s11
          let p ←
            fixed_set.keygen.KeyGen.hold
              {
                run := t,
                seed := w1,
                i := val1,
                root := w,
                role := w10,
                dz := w3,
                lower := w4,
                upper := w5,
                kept := 0#u8,
                mine := w11,
                first := w12,
                out := w8,
                guard := w9
              } message
          ok (core.result.Result.Ok p)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        fixed_set.keygen.Pending (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed_set.keygen.Pending (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::second]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.second
  (self : fixed_set.keygen.KeyGen) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    fixed_set.keygen.KeyGen)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
  let f ← fixed_set.keygen.KeyGen.draw self s
  let w ← frame.Framed.secret 64#usize f
  let v ← capped.ext.kem_public w
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s1 := alloc.vec.Vec.deref w1
  let w2 ← fixed_set.keygen.KeyGen.coin { self with dz := w }
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w2 ()
  let v1 ← pack.join s1 s2
  let entry ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s3 ←
    lift (Array.to_slice (Array.make 3#usize [ 115#u8, 105#u8, 103#u8 ]))
  let f1 ← fixed_set.keygen.KeyGen.draw { self with dz := w } s3
  let rnd ← frame.Framed.secret 32#usize f1
  let a := self.seed
  let s4 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
  let s5 := alloc.vec.Vec.deref entry
  let a1 ← fixed_set.transcript.Transcript.signed self.run self.i s5
  let s6 ← lift (Array.to_slice a1)
  let r ← fixed_set.describe.identity_sign a s4 s6 rnd
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s7 := alloc.vec.Vec.deref entry
    let w3 ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
    let s8 := alloc.vec.Vec.deref w3
    let v2 ← pack.join s7 s8
    let w4 ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
    let s9 := alloc.vec.Vec.deref w4
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
    ok (core.result.Result.Ok v3, { self with dz := w, mine := w4 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with dz := w })

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::try_draw]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.try_draw
  (self : fixed_set.keygen.KeyGen) (shape : gauss.Shape)
  (key : Array Std.U8 32#usize) (r : Std.U8) :
  Result fixed_set.keygen.Try
  := do
  let r1 ← fixed_set.keygen.KeyGen.row self
  let v ← fixed_set.keygen.KeyGen.set self
  let s := alloc.vec.Vec.deref v
  let o ← fixed_set.piece.draw r1 shape key self.run.sid s r
  match o with
  | none => ok { found := none, ended := true }
  | some x =>
    let r2 ← fixed_set.keygen.KeyGen.row self
    let s1 := alloc.vec.Vec.deref x
    let b ← fixed_set.check.norms r2 s1
    let b1 ← ct.open core.core.marker.CopyBool b
    if b1
    then ok { found := (some x), ended := true }
    else ok { found := none, ended := false }

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::next_draw]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.KeyGen.next_draw_loop.body
  (self : fixed_set.keygen.KeyGen) (key : Array Std.U8 32#usize)
  (shape : gauss.Shape) (iter : core.ops.range.Range Std.U8) («at» : Std.U8)
  (last : fixed_set.keygen.Try) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × Std.U8 ×
    fixed_set.keygen.Try) (Std.U8 × fixed_set.keygen.Try))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done («at», last))
  | some r =>
    if last.ended
    then ok (cont (iter1, «at», last))
    else
      let last1 ← fixed_set.keygen.KeyGen.try_draw self shape key r
      ok (cont (iter1, r, last1))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::next_draw]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.KeyGen.next_draw_loop
  (iter : core.ops.range.Range Std.U8) (self : fixed_set.keygen.KeyGen)
  (key : Array Std.U8 32#usize) (shape : gauss.Shape) («at» : Std.U8)
  (last : fixed_set.keygen.Try) :
  Result (Std.U8 × fixed_set.keygen.Try)
  := do
  loop
    (fun (iter1, at1, last1) => fixed_set.keygen.KeyGen.next_draw_loop.body
      self key shape iter1 at1 last1)
    (iter, «at», last)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::next_draw]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.next_draw
  (self : fixed_set.keygen.KeyGen) (key : Array Std.U8 32#usize)
  («from» : Std.U8) :
  Result (Std.U8 × (Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize)))))
  := do
  let r ← fixed_set.keygen.KeyGen.row self
  let shape ← fixed_set.piece.shape r
  let («at», last) ←
    fixed_set.keygen.KeyGen.next_draw_loop
      { start := «from», «end» := fixed_set.piece.TRIES } self key shape «from»
      { found := none, ended := false }
  ok («at», last.found)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::search]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.search
  (self : fixed_set.keygen.KeyGen) («from» : Std.U8) :
  Result (core.result.Result fixed_set.keygen.Next Abort)
  := do
  let r ← fixed_set.keygen.KeyGen.row self
  let w ← fixed_set.keygen.KeyGen.piece_seed self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let v ← fixed_set.keygen.KeyGen.set self
  let s1 := alloc.vec.Vec.deref v
  let key ← fixed_set.piece.piece_key r s self.run.sid s1
  let (r1, found) ← fixed_set.keygen.KeyGen.next_draw self key «from»
  match found with
  | none => ok (core.result.Result.Err Abort.Fault)
  | some x =>
    let r2 ← fixed_set.keygen.KeyGen.row self
    let v1 ← fixed_set.keygen.KeyGen.set self
    let s2 := alloc.vec.Vec.deref v1
    let label ← fixed_set.piece.check_label r2 self.run.sid s2 r1
    let r3 ← fixed_set.keygen.KeyGen.row self
    let s3 := alloc.vec.Vec.deref x
    let sampled ← fixed_set.check.Sampled.new r3 s3 key label
    let t ← capped.spectrum.Tables.new
    ok (core.result.Result.Ok (fixed_set.keygen.Next.Check
      { run := self, r := r1, x := x, label, sampled, tables := t }))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::send]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.send
  (self : fixed_set.keygen.KeyGen) (j : Std.U16) :
  Result fixed_set.keygen.Parcel
  := do
  let s ← fixed_set.transcript.Transcript.entry self.run 2#usize j
  let ek ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s { «end» := capped.ext.KEM }
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 109#u8 ]))
  let f ← fixed_set.keygen.KeyGen.draw self s1
  let f1 ← frame.Framed.word f j
  let f2 ← frame.Framed.part f1 ek
  let coins ← frame.Framed.secret 32#usize f2
  let (ct1, key) ← capped.ext.encaps ek coins
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.run.views 2#usize
  let s2 := alloc.vec.Vec.deref ct1
  let ps ← fixed_set.keygen.pair_secret key a self.i j s2
  let a1 ← fixed_set.keygen.tag ps
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) ct1
  let r ← fixed_set.keygen.KeyGen.row self
  let w1 ← fixed_set.keygen.pair_key r.set ps
  ok { mac := a1, ct := w, key := w1 }

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::send_all]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.KeyGen.send_all_loop.body
  (self : fixed_set.keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (tags : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  («private» : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (keys : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) ×
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8))) ((capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) ×
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (tags, «private», keys))
  | some j =>
    let p ← fixed_set.keygen.KeyGen.send self j
    let s ← lift (Array.to_slice p.mac)
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
    let v1 := p.ct
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «private» s1
    let a := p.key
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s2
    ok (cont (iter1, v, v2, v3))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::send_all]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.KeyGen.send_all_loop
  (iter : core.ops.range.Range Std.U16) (self : fixed_set.keygen.KeyGen)
  (tags : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  («private» : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (keys : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, tags1, private1, keys1) =>
      fixed_set.keygen.KeyGen.send_all_loop.body self iter1 tags1 private1
      keys1)
    (iter, tags, «private», keys)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::send_all]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.send_all
  (self : fixed_set.keygen.KeyGen) (first : Std.U16) («end» : Std.U16) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from «end»)
  let i1 ← 64#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let tags ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← lift (core.convert.num.FromUsizeU16.from «end»)
  let i3 ← capped.ext.KEM * i2
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i3
  let «private» ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i4 ← lift (core.convert.num.FromUsizeU16.from «end»)
  let i5 ← 32#usize * i4
  let v2 := alloc.vec.Vec.with_capacity Std.U8 i5
  let keys ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
  fixed_set.keygen.KeyGen.send_all_loop { start := first, «end» } self tags
    «private» keys

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::put_pair_ids]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.KeyGen.put_pair_ids_loop.body
  (self : fixed_set.keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let v := self.upper
    let s := alloc.vec.Vec.deref v
    let i ← j - self.i
    let i1 ← i - 1#u16
    let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
    let i3 ← 32#usize * i2
    let key ← capped.wipe.cut 32#usize s i3
    let r ← fixed_set.keygen.KeyGen.row self
    let a ← fixed_set.recover.key_id r.set key self.run.sid self.i j
    let s1 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::put_pair_ids]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.KeyGen.put_pair_ids_loop
  (iter : core.ops.range.Range Std.U16) (self : fixed_set.keygen.KeyGen)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.keygen.KeyGen.put_pair_ids_loop.body self
      iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::put_pair_ids]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.keygen.KeyGen.put_pair_ids
  (self : fixed_set.keygen.KeyGen) (first : Std.U16) («end» : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  fixed_set.keygen.KeyGen.put_pair_ids_loop { start := first, «end» } self out

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::identifiers]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.identifiers
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let r ← fixed_set.keygen.KeyGen.row self
  let w ← fixed_set.keygen.KeyGen.own_root self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let own ← fixed_set.recover.own_key r.set s
  let i ← fixed_set.describe.Description.t self.run.d
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← 64#usize * i1
  let i3 ← 64#usize + i2
  let v := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let r1 ← fixed_set.keygen.KeyGen.row self
  let a ← fixed_set.recover.key_id r1.set own self.run.sid self.i self.i
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i4 ← self.i + 1#u16
  let i5 ← fixed_set.describe.Description.t self.run.d
  let i6 ← i5 + 1#u16
  let v2 ← fixed_set.keygen.KeyGen.put_pair_ids self i4 i6 v1
  ok v2

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::opening]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.opening
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        111#u8, 112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8
        ]))
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.run.views 2#usize
  let s1 ← lift (Array.to_slice a)
  let f ← fixed_set.keygen.KeyGen.deal self s s1
  frame.Framed.stream f 48#usize

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::hidden_image]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.hidden_image
  (self : fixed_set.keygen.KeyGen) (x : Slice (Array Std.I32 256#usize)) :
  Result (core.result.Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← fixed_set.keygen.KeyGen.row self
  let r1 ← group.matrix r.set self.run.rho
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w ← fixed_set.keygen.KeyGen.opening self
    let s := alloc.vec.Vec.deref w
    let out ← fixed_set.transcript.Transcript.image_pad self.run self.i s
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out { start := 64#usize }
    let w1 ← fixed_set.piece.image val x
    let s2 := alloc.vec.Vec.deref w1
    let s3 ← capped.wipe.xor s1 s2
    let v := index_mut_back s3
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::third]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.third
  (self : fixed_set.keygen.KeyGen) (r : Std.U8)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (core.result.Result fixed_set.keygen.Next Abort)
  := do
  let i ← self.i + 1#u16
  let i1 ← fixed_set.describe.Description.t self.run.d
  let i2 ← i1 + 1#u16
  let (tags, «private», keys) ← fixed_set.keygen.KeyGen.send_all self i i2
  let s := alloc.vec.Vec.deref tags
  let w ←
    fixed_set.keygen.KeyGen.identifiers { self with upper := keys, kept := r }
  let s1 := alloc.vec.Vec.deref w
  let v ← pack.join s s1
  let named ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s2 := alloc.vec.Vec.deref named
  let r1 ←
    fixed_set.keygen.KeyGen.hidden_image { self with upper := keys, kept := r }
      x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s3 := alloc.vec.Vec.deref val
    let v1 ← pack.join s2 s3
    let w1 ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let s4 := alloc.vec.Vec.deref w1
    let s5 := alloc.vec.Vec.deref «private»
    let message ← pack.join s4 s5
    let p ←
      fixed_set.keygen.KeyGen.hold
        { self with upper := keys, kept := r, mine := w1 } message
    ok (core.result.Result.Ok (fixed_set.keygen.Next.Round p))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed_set.keygen.Next (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::fourth]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.fourth
  (self : fixed_set.keygen.KeyGen) :
  Result ((alloc.vec.Vec Std.U8) × fixed_set.keygen.KeyGen)
  := do
  let w ← fixed_set.keygen.KeyGen.opening self
  let s := alloc.vec.Vec.deref w
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s1 := alloc.vec.Vec.deref w1
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  ok (v1, { self with mine := w1 })

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::receive]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.receive
  (self : fixed_set.keygen.KeyGen) (j : Std.U16) (ct1 : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := self.dz
  let w ← capped.ext.decaps a ct1
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.run.views 2#usize
  fixed_set.keygen.pair_secret w a1 j self.i ct1

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::receive_all]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.KeyGen.receive_all_loop.body
  (self : fixed_set.keygen.KeyGen) (listed : Slice fixed_set.transcript.Listed)
  («private» : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16)
  (keys : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16 ×
    (capped.wipe.Wiped (alloc.vec.Vec Std.U8))) (Std.U16 × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (failed, keys))
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let v ← Slice.index_usize «private» a
    let s := alloc.vec.Vec.deref v
    let ps ← fixed_set.keygen.KeyGen.receive self i1 s
    let i2 := Slice.len «private»
    let i3 ← i2 - a
    let i4 ← i3 - 1#usize
    let «at» ← 64#usize * i4
    let i5 ← lift (UScalar.cast .U16 a)
    let i6 ← i5 + 1#u16
    let l ← Slice.index_usize listed a
    let i7 ← «at» + 64#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        l.entry { start := «at», «end» := i7 }
    let a1 ← fixed_set.keygen.tag ps
    let s2 ← lift (Array.to_slice a1)
    let b ← capped.wipe.same s1 s2
    let failed1 ← fixed_set.transcript.first failed i6 b
    let r ← fixed_set.keygen.KeyGen.row self
    let w ← fixed_set.keygen.pair_key r.set ps
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s3
    ok (cont (iter1, failed1, v1))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::receive_all]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.KeyGen.receive_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : fixed_set.keygen.KeyGen)
  (listed : Slice fixed_set.transcript.Listed)
  («private» : Slice (alloc.vec.Vec Std.U8)) (failed : Std.U16)
  (keys : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (Std.U16 × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, failed1, keys1) =>
      fixed_set.keygen.KeyGen.receive_all_loop.body self listed «private» iter1
      failed1 keys1)
    (iter, failed, keys)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::receive_all]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.receive_all
  (self : fixed_set.keygen.KeyGen) (listed : Slice fixed_set.transcript.Listed)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U16 × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len «private»
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let keys ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len «private»
  fixed_set.keygen.KeyGen.receive_all_loop { start := 0#usize, «end» := i2 }
    self listed «private» 0#u16 keys

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::read_reply]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.read_reply
  (self : fixed_set.keygen.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← fixed_set.describe.Description.t self.run.d
  let i1 ← i + 1#u16
  let lens ← fixed_set.transcript.Transcript.listed_lens self.run i1
  let senders ←
    if self.run.round = 3#u16
    then
      do
      let i2 ← lift (core.convert.num.FromUsizeU16.from self.i)
      i2 - 1#usize
    else ok 0#usize
  let i2 := alloc.vec.Vec.len lens
  let i3 ← i2 + senders
  let lens1 ← alloc.vec.Vec.resize core.clone.CloneUsize lens i3 capped.ext.KEM
  let s := alloc.vec.Vec.deref lens1
  fixed_set.transcript.split b s

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::take]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.take
  (self : fixed_set.keygen.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × fixed_set.keygen.KeyGen)
  := do
  let r ← fixed_set.keygen.KeyGen.read_reply self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.i)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) val i1
    let s := alloc.vec.Vec.deref v
    let v1 := self.mine
    let s1 := alloc.vec.Vec.deref v1
    let b1 ← capped.wipe.same s s1
    if b1
    then
      let r1 ← fixed_set.keygen.KeyGen.row self
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          (alloc.vec.Vec Std.U8)) val { «end» := r1.t }
      let listed ← fixed_set.transcript.Transcript.all_listed self.run s2
      if self.run.round = 3#u16
      then
        let s3 := alloc.vec.Vec.deref listed
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            (alloc.vec.Vec Std.U8)) val { start := r1.t }
        let (failed, keys) ← fixed_set.keygen.KeyGen.receive_all self s3 s4
        let r2 ← fixed_set.transcript.nobody failed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r3, t) ← fixed_set.transcript.Transcript.close self.run listed
          ok (r3, { self with run := t, lower := keys })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r3, self)
      else
        let (r2, t) ← fixed_set.transcript.Transcript.close self.run listed
        ok (r2, { self with run := t })
    else ok (core.result.Result.Err Abort.Nobody, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::secret]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.secret
  (self : fixed_set.keygen.KeyGen) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let r ← fixed_set.keygen.KeyGen.row self
  let i ← fixed_set.record.box_len r.t
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let w ← fixed_set.keygen.KeyGen.own_root self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let v2 := self.lower
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s1
  let v4 := self.upper
  let s2 := alloc.vec.Vec.deref v4
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s2
  let w1 ← fixed_set.keygen.KeyGen.piece_seed self
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
  let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s3
  let v7 ← alloc.vec.Vec.push v6 self.kept
  ok v7

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::certify]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.certify
  (self : fixed_set.keygen.KeyGen) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a ← fixed_set.transcript.Transcript.view self.run
  let s := alloc.vec.Vec.deref self.run.public
  let r ← fixed_set.record.Made.new self.run.d a s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 := self.seed
    let w ← fixed_set.keygen.KeyGen.secret self
    let s1 := alloc.vec.Vec.deref w
    let v ← fixed_set.recover.close_box a1 val.g.gid self.i s1
    let boxed ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let s2 := alloc.vec.Vec.deref boxed
    let r1 ← fixed_set.recover.open_box a1 val.g.gid self.i s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref val1
      let r2 ← fixed_set.recover.load val self.i s3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 ←
          lift (Array.to_slice (Array.make 3#usize [ 115#u8, 105#u8, 103#u8 ]))
        let f ← fixed_set.keygen.KeyGen.draw self s4
        let rnd ← frame.Framed.secret 32#usize f
        let s5 ←
          lift (Array.to_slice
            (Array.make 7#usize [
              99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
              ]))
        let s6 := alloc.vec.Vec.deref boxed
        let a2 ← fixed_set.record.certified val.g.gid self.i s6
        let s7 ← lift (Array.to_slice a2)
        let r3 ← fixed_set.describe.identity_sign a1 s5 s7 rnd
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s8 := alloc.vec.Vec.deref boxed
          let w1 ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val2
          let s9 := alloc.vec.Vec.deref w1
          let v1 ← pack.join s8 s9
          ok (core.result.Result.Ok v1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::KeyGen}::reply]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.KeyGen.reply
  (self : fixed_set.keygen.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result fixed_set.keygen.Next Abort)
  := do
  let r ← fixed_set.keygen.KeyGen.guarded self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1) ← fixed_set.keygen.KeyGen.take self b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      if self1.run.round > 4#u16
      then
        let r2 ← fixed_set.keygen.KeyGen.certify self1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let message ←
            capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
          let a ← fixed_set.keygen.KeyGen.mark self1
          ok (core.result.Result.Ok (fixed_set.keygen.Next.Certified
            { mark := a, message }))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            fixed_set.keygen.Next (core.convert.FromSame Abort) residual
      else
        if self1.run.round = 3#u16
        then
          let w ← fixed_set.keygen.KeyGen.waiting self1
          fixed_set.keygen.KeyGen.search { self1 with guard := w } 0#u8
        else
          if self1.run.round = 2#u16
          then
            let (r2, self2) ← fixed_set.keygen.KeyGen.second self1
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let p ← fixed_set.keygen.KeyGen.hold self2 val
              ok (core.result.Result.Ok (fixed_set.keygen.Next.Round p))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                fixed_set.keygen.Next (core.convert.FromSame Abort) residual
          else
            let (message, self2) ← fixed_set.keygen.KeyGen.fourth self1
            let p ← fixed_set.keygen.KeyGen.hold self2 message
            ok (core.result.Result.Ok (fixed_set.keygen.Next.Round p))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        fixed_set.keygen.Next (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed_set.keygen.Next (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::keygen::follows]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.follows
  (x : fixed_set.check.Tally) (label : Array Std.U8 64#usize) («at» : Std.U64)
  :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x.label label
  if b
  then if x.from = «at»
       then ok (x.to >= «at»)
       else ok false
  else ok false

/-- [rime_earned::fixed_set::keygen::tile]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.tile_loop.body
  (tallies : Slice fixed_set.check.Tally) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.U64) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Bool)
    (Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», fine))
  | some a =>
    let t ← Slice.index_usize tallies a
    let b ← fixed_set.keygen.follows t label «at»
    let t1 ← Slice.index_usize tallies a
    ok (cont (iter1, t1.to, fine && b))

/-- [rime_earned::fixed_set::keygen::tile]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.tile_loop
  (iter : core.ops.range.Range Std.Usize)
  (tallies : Slice fixed_set.check.Tally) (label : Array Std.U8 64#usize)
  («at» : Std.U64) (fine : Bool) :
  Result (Std.U64 × Bool)
  := do
  loop
    (fun (iter1, at1, fine1) => fixed_set.keygen.tile_loop.body tallies label
      iter1 at1 fine1)
    (iter, «at», fine)

/-- [rime_earned::fixed_set::keygen::tile]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.tile
  (tallies : Slice fixed_set.check.Tally) (label : Array Std.U8 64#usize)
  («end» : Std.U64) :
  Result Bool
  := do
  let i := Slice.len tallies
  let («at», fine) ←
    fixed_set.keygen.tile_loop { start := 0#usize, «end» := i } tallies label
      0#u64 true
  if fine
  then ok («at» = «end»)
  else ok false

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Search}::samples]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Search.samples
  (self : fixed_set.keygen.Search) : Result Std.U64 := do
  let r ← fixed_set.keygen.KeyGen.row self.run
  ok r.nc

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Search}::part]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Search.part
  (self : fixed_set.keygen.Search) («from» : Std.U64) («to» : Std.U64) :
  Result fixed_set.check.Tally
  := do
  let i ← fixed_set.keygen.Search.samples self
  let to1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 «to» i
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 «from» to1
  fixed_set.check.Sampled.part self.sampled self.tables i1 to1

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Search}::finish]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Search.finish
  (self : fixed_set.keygen.Search)
  (tallies : alloc.vec.Vec fixed_set.check.Tally) :
  Result (core.result.Result fixed_set.keygen.Next Abort)
  := do
  let r ← fixed_set.keygen.KeyGen.guarded self.run
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref tallies
    let i ← fixed_set.keygen.Search.samples self
    let b ← fixed_set.keygen.tile s self.label i
    if b
    then
      let r1 ← fixed_set.keygen.KeyGen.row self.run
      let s1 := alloc.vec.Vec.deref tallies
      let b1 ← fixed_set.check.passes r1 s1
      let b2 ← ct.open core.core.marker.CopyBool b1
      if b2
      then
        let v := self.x
        let s2 := alloc.vec.Vec.deref v
        fixed_set.keygen.KeyGen.third self.run self.r s2
      else let i1 ← self.r + 1#u8
           fixed_set.keygen.KeyGen.search self.run i1
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed_set.keygen.Next (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::new]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result fixed_set.keygen.Relay Abort)
  := do
  let r ← fixed_set.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← fixed_set.transcript.Transcript.new val
    ok (core.result.Result.Ok { run := t })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed_set.keygen.Relay (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::read]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.read
  (self : fixed_set.keygen.Relay) (j : Std.U16) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← fixed_set.transcript.Transcript.listed_len self.run j
  let lens ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.Usize) i
  let receivers ←
    if self.run.round = 3#u16
    then
      do
      let i1 ← fixed_set.describe.Description.t self.run.d
      let i2 ← i1 - j
      ok (core.convert.num.FromUsizeU16.from i2)
    else ok 0#usize
  let i1 ← 1#usize + receivers
  let lens1 ← alloc.vec.Vec.resize core.clone.CloneUsize lens i1 capped.ext.KEM
  let s := alloc.vec.Vec.deref lens1
  fixed_set.transcript.split b s

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::read_all]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.Relay.read_all_loop.body
  (self : fixed_set.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16)
  (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16 ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))) (Std.U16 ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (failed, out))
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let v ← Slice.index_usize messages a
    let s := alloc.vec.Vec.deref v
    let r ← fixed_set.keygen.Relay.read self i1 s
    match r with
    | core.result.Result.Ok parts =>
      let out1 ← alloc.vec.Vec.push out parts
      ok (cont (iter1, failed, out1))
    | core.result.Result.Err _ =>
      let i2 ← lift (UScalar.cast .U16 a)
      let i3 ← i2 + 1#u16
      let failed1 ← fixed_set.transcript.first failed i3 false
      ok (cont (iter1, failed1, out))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::read_all]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.Relay.read_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : fixed_set.keygen.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (failed : Std.U16)
  (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (Std.U16 × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, failed1, out1) => fixed_set.keygen.Relay.read_all_loop.body
      self messages iter1 failed1 out1)
    (iter, failed, out)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::read_all]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.read_all
  (self : fixed_set.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U16 × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let i := Slice.len messages
  fixed_set.keygen.Relay.read_all_loop { start := 0#usize, «end» := i } self
    messages 0#u16 (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8)))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::certifies]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.certifies
  (self : fixed_set.keygen.Relay) (gid : Array Std.U8 64#usize) (j : Std.U16)
  (c : Slice Std.U8) :
  Result Bool
  := do
  let len ← fixed_set.record.box_len self.run.d.row.t
  let i := Slice.len c
  let i1 ← len + capped.ext.SIGNATURE
  if i = i1
  then
    let s ← fixed_set.describe.Description.key self.run.d j
    let s1 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
          ]))
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) c
        { «end» := len }
    let a ← fixed_set.record.certified gid j s2
    let s3 ← lift (Array.to_slice a)
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) c
        { start := len }
    fixed_set.describe.identity_verify s s1 s3 s4
  else ok false

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::gid]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.gid
  (self : fixed_set.keygen.Relay) : Result (Array Std.U8 64#usize) := do
  let a ← fixed_set.transcript.Transcript.view self.run
  let s := alloc.vec.Vec.deref self.run.public
  fixed_set.record.key_name self.run.d.pid a s

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::takes]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.takes
  (self : fixed_set.keygen.Relay) (j : Std.U16) (message : Slice Std.U8) :
  Result Bool
  := do
  if j < 1#u16
  then ok false
  else
    let i ← fixed_set.describe.Description.t self.run.d
    if j > i
    then ok false
    else
      if self.run.round > 4#u16
      then
        let i1 := Slice.len message
        let i2 ← fixed_set.record.box_len self.run.d.row.t
        let i3 ← i2 + capped.ext.SIGNATURE
        if i1 = i3
        then
          let a ← fixed_set.keygen.Relay.gid self
          fixed_set.keygen.Relay.certifies self a j message
        else ok false
      else
        let r ← fixed_set.keygen.Relay.read self j message
        match r with
        | core.result.Result.Ok parts =>
          let v ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) parts 0#usize
          let s := alloc.vec.Vec.deref v
          fixed_set.transcript.Transcript.fits self.run j s
        | core.result.Result.Err _ => ok false

/-- [rime_earned::fixed_set::keygen::reply_to]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.reply_to_loop.body
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize parts m
    let i ← a - m
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::keygen::reply_to]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.reply_to_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (a : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.keygen.reply_to_loop.body parts a iter1
      out1)
    (iter, out)

/-- [rime_earned::fixed_set::keygen::reply_to]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.reply_to
  (all : Slice Std.U8) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (a : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 all
  fixed_set.keygen.reply_to_loop { start := 0#usize, «end» := a } parts a out

/-- [rime_earned::fixed_set::keygen::replies]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.replies_loop.body
  (all : Slice Std.U8) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  («private» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← a * «private»
    let v ← fixed_set.keygen.reply_to all parts i
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::keygen::replies]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.replies_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  («private» : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => fixed_set.keygen.replies_loop.body all parts
      «private» iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::keygen::replies]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.replies
  (all : Slice Std.U8) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  («private» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  fixed_set.keygen.replies_loop { start := 0#usize, «end» := i } all parts
    «private» (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime_earned::fixed_set::keygen::heads]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.heads_loop.body
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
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
    let v ← Slice.index_usize parts a
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v 0#usize
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::keygen::heads]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.heads_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => fixed_set.keygen.heads_loop.body parts iter1 out1)
    (iter, out)

/-- [rime_earned::fixed_set::keygen::heads]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.heads
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  fixed_set.keygen.heads_loop { start := 0#usize, «end» := i } parts
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::round]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.round
  (self : fixed_set.keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    fixed_set.keygen.Relay)
  := do
  let i := Slice.len messages
  if i != self.run.d.row.t
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    if self.run.round > 4#u16
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let (failed, parts) ← fixed_set.keygen.Relay.read_all self messages
      let r ← fixed_set.transcript.nobody failed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref parts
        let «public» ← fixed_set.keygen.heads s
        let s1 := alloc.vec.Vec.deref «public»
        let v ← fixed_set.transcript.concat s1
        let s2 := alloc.vec.Vec.deref v
        let s3 := alloc.vec.Vec.deref parts
        let i1 ←
          lift (core.convert.num.FromUsizeBool.from (self.run.round = 3#u16))
        let out ← fixed_set.keygen.replies s2 s3 i1
        let s4 := alloc.vec.Vec.deref «public»
        let listed ← fixed_set.transcript.Transcript.all_listed self.run s4
        let (r1, t) ← fixed_set.transcript.Transcript.close self.run listed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok out, { run := t })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
          ok (r2, { run := t })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r1, self)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::uncertified]: loop body 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.keygen.Relay.uncertified_loop.body
  (self : fixed_set.keygen.Relay) (gid : Array Std.U8 64#usize)
  (certifications : Slice (alloc.vec.Vec Std.U8))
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
    let v ← Slice.index_usize certifications a
    let s := alloc.vec.Vec.deref v
    let b ← fixed_set.keygen.Relay.certifies self gid i3 s
    let failed1 ← fixed_set.transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::uncertified]: loop 0:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.keygen.Relay.uncertified_loop
  (iter : core.ops.range.Range Std.Usize) (self : fixed_set.keygen.Relay)
  (gid : Array Std.U8 64#usize) (certifications : Slice (alloc.vec.Vec Std.U8))
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => fixed_set.keygen.Relay.uncertified_loop.body self
      gid certifications iter1 failed1)
    (iter, failed)

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::uncertified]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.uncertified
  (self : fixed_set.keygen.Relay) (gid : Array Std.U8 64#usize)
  (certifications : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i := Slice.len certifications
  fixed_set.keygen.Relay.uncertified_loop { start := 0#usize, «end» := i } self
    gid certifications 0#u16

/-- [rime_earned::fixed_set::keygen::{rime_earned::fixed_set::keygen::Relay}::finish]:
    Source: 'rime-earned/src/fixed_set/keygen.rs' -/
def _root_.rime_earned.fixed_set.keygen.Relay.finish
  (self : fixed_set.keygen.Relay)
  (certifications : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len certifications
  if i != self.run.d.row.t
  then ok (core.result.Result.Err Abort.Refused)
  else
    if self.run.round != 5#u16
    then ok (core.result.Result.Err Abort.Refused)
    else
      let a ← fixed_set.keygen.Relay.gid self
      let i1 ← fixed_set.keygen.Relay.uncertified self a certifications
      let r ← fixed_set.transcript.nobody i1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i2 := alloc.vec.Vec.len self.run.d.bytes
        let i3 ← lift (UScalar.cast .U32 i2)
        let a1 ← lift (core.num.U32.to_le_bytes i3)
        let s ← lift (Array.to_slice a1)
        let s1 := alloc.vec.Vec.deref self.run.d.bytes
        let data ← pack.join s s1
        let a2 ← fixed_set.transcript.Transcript.view self.run
        let s2 ← lift (Array.to_slice a2)
        let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s2
        let s3 := alloc.vec.Vec.deref self.run.public
        let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s3
        let v ← fixed_set.transcript.concat certifications
        let s4 := alloc.vec.Vec.deref v
        let data3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data2 s4
        ok (core.result.Result.Ok data3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end rime_earned
