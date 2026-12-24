-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Describe
import Rust.Ogive.Funs.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Group
import Rust.Ogive.Funs.Load
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Piece
import Rust.Ogive.Funs.Record
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Transcript
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::keygen::pair_secret]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.pair_secret
  (key : Array Std.U8 32#usize) (view : Array Std.U8 64#usize) (i : Std.U16)
  (j : Std.U16) (ct1 : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice key)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice view)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.word f3 j
  let f5 ← frame.Framed.part f4 ct1
  frame.Framed.secret 64#usize f5

/-- [ogive::keygen::padded]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.padded
  (ps : Array Std.U8 64#usize) (x : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice ps)
  let f1 ← frame.Framed.part f s1
  let i := Slice.len x
  let out ← frame.Framed.stream f1 i
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s3 ← wipe.xor s2 x
  let v := deref_mut_back s3
  ok v

/-- [ogive::keygen::tag]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.tag
  (ps : Array Std.U8 64#usize) (x : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 116#u8, 97#u8, 103#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice ps)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 x
  frame.Framed.public 64#usize f2

/-- [ogive::keygen::pair_key]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.pair_key
  (terms : describe.Terms) (ps : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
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
  let f2 ← frame.h terms.form s2
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) given ()
  let f3 ← frame.Framed.part f2 s3
  frame.Framed.secret 32#usize f3

/-- [ogive::keygen::stale]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.stale
  (seed : Array Std.U8 32#usize) (fresh : Array Std.U8 32#usize) :
  Result Bool
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice a)
  let b ← wipe.same s s1
  if b
  then ok true
  else
    let s2 ← lift (Array.to_slice fresh)
    let s3 ← lift (Array.to_slice seed)
    wipe.same s2 s3

/-- [ogive::keygen::{ogive::keygen::KeyGen}::terms]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.terms (self : keygen.KeyGen) : Result describe.Terms := do
  ok self.run.d.terms

/-- [ogive::keygen::{ogive::keygen::KeyGen}::draw]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.draw
  (self : keygen.KeyGen) («name» : Slice Std.U8) : Result frame.Framed := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 114#u8, 97#u8, 119#u8 ]))
  let f ← frame.hk s
  let a := self.root
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let a1 ← transcript.Transcript.view self.run
  let s2 ← lift (Array.to_slice a1)
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.part f2 «name»

/-- [ogive::keygen::{ogive::keygen::KeyGen}::deal]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.deal
  (self : keygen.KeyGen) («name» : Slice Std.U8) (x : Slice Std.U8) :
  Result frame.Framed
  := do
  let t ← keygen.KeyGen.terms self
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        100#u8, 107#u8, 103#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let f ← frame.h t.form s
  let a := self.role
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 «name»
  frame.Framed.part f2 x

/-- [ogive::keygen::{ogive::keygen::KeyGen}::coin]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.coin
  (self : keygen.KeyGen) : Result (wipe.Wiped (Array Std.U8 32#usize)) := do
  let a := Array.repeat 2#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
  let s1 ← lift (Array.to_slice a)
  let f ← keygen.KeyGen.deal self s s1
  frame.Framed.secret 32#usize f

/-- [ogive::keygen::{ogive::keygen::KeyGen}::own_root]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.own_root
  (self : keygen.KeyGen) : Result (wipe.Wiped (Array Std.U8 32#usize)) := do
  let a := Array.repeat 2#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 111#u8, 111#u8, 116#u8 ]))
  let s1 ← lift (Array.to_slice a)
  let f ← keygen.KeyGen.deal self s s1
  frame.Framed.secret 32#usize f

/-- [ogive::keygen::{ogive::keygen::KeyGen}::dealt]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.dealt
  (self : keygen.KeyGen) : Result (alloc.vec.Vec Std.U16) := do
  let t ← keygen.KeyGen.terms self
  let s := alloc.vec.Vec.deref t.blocks
  sets.dealt s self.i

/-- [ogive::keygen::{ogive::keygen::KeyGen}::dealt_seed]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.dealt_seed
  (self : keygen.KeyGen) (c : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 101#u8, 101#u8, 100#u8 ]))
  let a ← lift (core.num.U16.to_le_bytes c)
  let s1 ← lift (Array.to_slice a)
  let f ← keygen.KeyGen.deal self s s1
  frame.Framed.secret 32#usize f

/-- [ogive::keygen::{ogive::keygen::KeyGen}::dealt_seeds]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.dealt_seeds_loop.body
  (self : keygen.KeyGen) (list1 : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize list1 m
    let w ← keygen.KeyGen.dealt_seed self i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, v))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::dealt_seeds]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.dealt_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (list1 : Slice Std.U16) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.dealt_seeds_loop.body self list1 iter1
      out1)
    (iter, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::dealt_seeds]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.dealt_seeds
  (self : keygen.KeyGen) (list1 : Slice Std.U16) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len list1
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len list1
  keygen.KeyGen.dealt_seeds_loop { start := 0#usize, «end» := i2 } self list1
    out

/-- [ogive::keygen::{ogive::keygen::KeyGen}::deal_to]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.deal_to
  (self : keygen.KeyGen) (j : Std.U16) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let t ← keygen.KeyGen.terms self
  let v ← transcript.sent t self.i j
  let s := alloc.vec.Vec.deref v
  keygen.KeyGen.dealt_seeds self s

/-- [ogive::keygen::{ogive::keygen::KeyGen}::deal_digest]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.deal_digest
  (self : keygen.KeyGen) (j : Std.U16) : Result (Array Std.U8 64#usize) := do
  let w ← keygen.KeyGen.deal_to self j
  let s := alloc.vec.Vec.deref w
  transcript.Transcript.deal_digest self.run self.i j s

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_deal_digests]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.put_deal_digests_loop.body
  (self : keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← keygen.KeyGen.deal_digest self j
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_deal_digests]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.put_deal_digests_loop
  (iter : core.ops.range.Range Std.U16) (self : keygen.KeyGen)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.put_deal_digests_loop.body self iter1
      out1)
    (iter, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_deal_digests]:
    Source: 'ogive/src/keygen.rs' -/
@[reducible]
def _root_.ogive.keygen.KeyGen.put_deal_digests
  (self : keygen.KeyGen) (first : Std.U16) («end» : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  keygen.KeyGen.put_deal_digests_loop { start := first, «end» } self out

/-- [ogive::keygen::{ogive::keygen::KeyGen}::first_entry]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.first_entry
  (self : keygen.KeyGen) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let f ← keygen.KeyGen.draw self s
  let nonce1 ← frame.Framed.public 32#usize f
  let s1 ← lift (Array.to_slice nonce1)
  let w ← keygen.KeyGen.coin self
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let v ← transcript.Transcript.coin_digest self.run self.i s2
  let s3 := alloc.vec.Vec.deref v
  let out ← pack.join s1 s3
  let i ← self.i + 1#u16
  let t ← keygen.KeyGen.terms self
  let i1 ← t.n + 1#u16
  keygen.KeyGen.put_deal_digests self i i1 out

/-- [ogive::keygen::{ogive::keygen::KeyGen}::start]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.start
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← describe.Description.party_of val seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← keygen.stale seed fresh
      if b
      then ok (core.result.Result.Err Abort.Refused)
      else
        let s ←
          lift (Array.to_slice (Array.make 3#usize [ 114#u8, 117#u8, 110#u8 ]))
        let f ← frame.hk s
        let s1 ← lift (Array.to_slice seed)
        let f1 ← frame.Framed.part f s1
        let s2 ← lift (Array.to_slice val.did)
        let f2 ← frame.Framed.part f1 s2
        let s3 ← lift (Array.to_slice fresh)
        let f3 ← frame.Framed.part f2 s3
        let w ← frame.Framed.secret 64#usize f3
        let t ← transcript.Transcript.new val
        let s4 ← lift (Array.to_slice seed)
        let w1 ← wipe.cut 32#usize s4 0#usize
        let a := Array.repeat 64#usize 0#u8
        let w2 ←
          wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
        let a1 := Array.repeat 64#usize 0#u8
        let w3 ←
          wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
        let w4 ←
          wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U8)
        let w5 ←
          wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U8)
        let s5 ←
          lift (Array.to_slice
            (Array.make 4#usize [ 114#u8, 111#u8, 108#u8, 101#u8 ]))
        let f4 ←
          keygen.KeyGen.draw
            {
              run := t,
              seed := w1,
              i := val1,
              root := w,
              role := w2,
              dz := w3,
              lower := w4,
              upper := w5,
              deals := (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8))),
              mine := (alloc.vec.Vec.new Std.U8)
            } s5
        let w6 ← frame.Framed.secret 64#usize f4
        let v ←
          keygen.KeyGen.first_entry
            {
              run := t,
              seed := w1,
              i := val1,
              root := w,
              role := w6,
              dz := w3,
              lower := w4,
              upper := w5,
              deals := (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8))),
              mine := (alloc.vec.Vec.new Std.U8)
            }
        let message ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
        ok (core.result.Result.Ok
          ({
             run := t,
             seed := w1,
             i := val1,
             root := w,
             role := w6,
             dz := w3,
             lower := w4,
             upper := w5,
             deals := (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8))),
             mine := v
           }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [ogive::keygen::{ogive::keygen::KeyGen}::second]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.second
  (self : keygen.KeyGen) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
  let f ← keygen.KeyGen.draw self s
  let w ← frame.Framed.secret 64#usize f
  let v ← ext.kem_public w
  let s1 := alloc.vec.Vec.deref v
  let w1 ← keygen.KeyGen.coin { self with dz := w }
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
  let v1 ← pack.join s1 s2
  let entry ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s3 ←
    lift (Array.to_slice (Array.make 3#usize [ 115#u8, 105#u8, 103#u8 ]))
  let f1 ← keygen.KeyGen.draw { self with dz := w } s3
  let rnd ← frame.Framed.secret 32#usize f1
  let a := self.seed
  let s4 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 111#u8, 117#u8, 110#u8, 100#u8 ]))
  let s5 := alloc.vec.Vec.deref entry
  let a1 ← transcript.Transcript.signed self.run self.i s5
  let s6 ← lift (Array.to_slice a1)
  let r ← describe.identity_sign a s4 s6 rnd
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s7 := alloc.vec.Vec.deref entry
    let s8 := alloc.vec.Vec.deref val
    let v2 ← pack.join s7 s8
    let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v2
    ok (core.result.Result.Ok v3, { self with dz := w, mine := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with dz := w })

/-- [ogive::keygen::{ogive::keygen::KeyGen}::send]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.send
  (self : keygen.KeyGen) (j : Std.U16) : Result keygen.Parcel := do
  let s ← transcript.Transcript.entry self.run 2#usize j
  let ek ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s { «end» := ext.KEM }
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 109#u8 ]))
  let f ← keygen.KeyGen.draw self s1
  let f1 ← frame.Framed.word f j
  let f2 ← frame.Framed.part f1 ek
  let coins ← frame.Framed.secret 32#usize f2
  let (ct1, key) ← ext.encaps ek coins
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.run.views 2#usize
  let s2 := alloc.vec.Vec.deref ct1
  let ps ← keygen.pair_secret key a self.i j s2
  let w ← keygen.KeyGen.deal_to self j
  let s3 := alloc.vec.Vec.deref w
  let x ← keygen.padded ps s3
  let s4 := alloc.vec.Vec.deref x
  let a1 ← keygen.tag ps s4
  let s5 := alloc.vec.Vec.deref ct1
  let s6 := alloc.vec.Vec.deref x
  let v ← pack.join s5 s6
  let t ← keygen.KeyGen.terms self
  let w1 ← keygen.pair_key t ps
  ok { mac := a1, «private» := v, key := w1 }

/-- [ogive::keygen::{ogive::keygen::KeyGen}::send_all]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.send_all_loop.body
  (self : keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (tags : alloc.vec.Vec Std.U8) («private» : alloc.vec.Vec Std.U8)
  (keys : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec Std.U8) × (wipe.Wiped (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (tags, «private», keys))
  | some j =>
    let p ← keygen.KeyGen.send self j
    let s ← lift (Array.to_slice p.mac)
    let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s
    let s1 := alloc.vec.Vec.deref p.private
    let private1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «private» s1
    let a := p.key
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s2
    ok (cont (iter1, tags1, private1, v))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::send_all]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.send_all_loop
  (iter : core.ops.range.Range Std.U16) (self : keygen.KeyGen)
  (tags : alloc.vec.Vec Std.U8) («private» : alloc.vec.Vec Std.U8)
  (keys : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, tags1, private1, keys1) => keygen.KeyGen.send_all_loop.body
      self iter1 tags1 private1 keys1)
    (iter, tags, «private», keys)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::send_all]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.send_all
  (self : keygen.KeyGen) (first : Std.U16) («end» : Std.U16) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)))
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from «end»)
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let keys ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  keygen.KeyGen.send_all_loop { start := first, «end» } self (alloc.vec.Vec.new
    Std.U8) (alloc.vec.Vec.new Std.U8) keys

/-- [ogive::keygen::{ogive::keygen::KeyGen}::seed_id]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.seed_id
  (self : keygen.KeyGen) (c : Std.U16) : Result (Array Std.U8 64#usize) := do
  let t ← keygen.KeyGen.terms self
  let w ← keygen.KeyGen.dealt_seed self c
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  load.seed_id t s self.run.sid c

/-- [ogive::keygen::{ogive::keygen::KeyGen}::seed_ids]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.seed_ids_loop.body
  (self : keygen.KeyGen) (dealt : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize dealt m
    let a ← keygen.KeyGen.seed_id self i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::seed_ids]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.seed_ids_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (dealt : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.seed_ids_loop.body self dealt iter1
      out1)
    (iter, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::seed_ids]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.seed_ids
  (self : keygen.KeyGen) (dealt : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len dealt
  keygen.KeyGen.seed_ids_loop { start := 0#usize, «end» := i } self dealt
    (alloc.vec.Vec.new Std.U8)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::own_id]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.own_id
  (self : keygen.KeyGen) : Result (Array Std.U8 64#usize) := do
  let t ← keygen.KeyGen.terms self
  let w ← keygen.KeyGen.own_root self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let own ← load.root_key t s
  let t1 ← keygen.KeyGen.terms self
  load.key_id t1 own self.run.sid self.i self.i

/-- [ogive::keygen::{ogive::keygen::KeyGen}::pair_id]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.pair_id
  (self : keygen.KeyGen) (j : Std.U16) : Result (Array Std.U8 64#usize) := do
  let v := self.upper
  let s := alloc.vec.Vec.deref v
  let i ← j - self.i
  let i1 ← i - 1#u16
  let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
  let i3 ← 32#usize * i2
  let key ← wipe.cut 32#usize s i3
  let t ← keygen.KeyGen.terms self
  load.key_id t key self.run.sid self.i j

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_pair_ids]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.put_pair_ids_loop.body
  (self : keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← keygen.KeyGen.pair_id self j
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_pair_ids]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.put_pair_ids_loop
  (iter : core.ops.range.Range Std.U16) (self : keygen.KeyGen)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.put_pair_ids_loop.body self iter1 out1)
    (iter, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_pair_ids]:
    Source: 'ogive/src/keygen.rs' -/
@[reducible]
def _root_.ogive.keygen.KeyGen.put_pair_ids
  (self : keygen.KeyGen) (first : Std.U16) («end» : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  keygen.KeyGen.put_pair_ids_loop { start := first, «end» } self out

/-- [ogive::keygen::{ogive::keygen::KeyGen}::pair_ids]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.pair_ids
  (self : keygen.KeyGen) : Result (alloc.vec.Vec Std.U8) := do
  let a ← keygen.KeyGen.own_id self
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← self.i + 1#u16
  let t ← keygen.KeyGen.terms self
  let i1 ← t.n + 1#u16
  keygen.KeyGen.put_pair_ids self i i1 out

/-- [ogive::keygen::{ogive::keygen::KeyGen}::identifiers]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.identifiers
  (self : keygen.KeyGen) : Result (alloc.vec.Vec Std.U8) := do
  let t ← keygen.KeyGen.terms self
  let b ← describe.Terms.seeded t
  if b
  then
    let v ← keygen.KeyGen.dealt self
    let s := alloc.vec.Vec.deref v
    keygen.KeyGen.seed_ids self s
  else keygen.KeyGen.pair_ids self

/-- [ogive::keygen::{ogive::keygen::KeyGen}::opening]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.opening
  (self : keygen.KeyGen) : Result (wipe.Wiped (alloc.vec.Vec Std.U8)) := do
  let v ← keygen.KeyGen.dealt self
  let i := alloc.vec.Vec.len v
  let deals ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 1#usize
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        111#u8, 112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8
        ]))
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.run.views 2#usize
  let s1 ← lift (Array.to_slice a)
  let f ← keygen.KeyGen.deal self s s1
  let i1 ← 48#usize * deals
  frame.Framed.stream f i1

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_image]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.put_image_loop.body
  («at» : Std.Usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let i ← 736#usize * l
    let i1 ← «at» + i
    let out1 ← mldsa.encode.pack a 23#u32 out i1
    ok (cont (iter1, out1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_image]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.put_image_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (out : Slice Std.U8) (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.put_image_loop.body «at» v iter1 out1)
    (iter, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_image]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.put_image
  (self : keygen.KeyGen) (a : mldsa.ring.Matrix) (c : Std.U16)
  («at» : Std.Usize) (out : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let t ← keygen.KeyGen.terms self
  let w ← keygen.KeyGen.dealt_seed self c
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let o ← piece.piece t s self.run.sid c
  match o with
  | none => ok (false, out)
  | some x =>
    let w1 ← piece.image a x
    let i := alloc.vec.Vec.len w1
    let out1 ←
      keygen.KeyGen.put_image_loop { start := 0#usize, «end» := i } «at» out w1
    ok (true, out1)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::hidden_images]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.hidden_images_loop.body
  (d : describe.Description) (i : Std.U16)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec transcript.Listed))
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (w : wipe.Wiped (Array Std.U8 32#usize))
  (i1 : Std.U16) (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 64#usize))
  (w3 : wipe.Wiped (Array Std.U8 64#usize))
  (w4 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec Std.U8) (dealt : alloc.vec.Vec Std.U16)
  (a2 : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (Bool × (wipe.Wiped (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, out))
  | some m =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) dealt
        m
    let i3 ← piece.IMAGE
    let i4 ← i3 * m
    let i5 ← 64#usize + i4
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (b, s1) ←
      keygen.KeyGen.put_image
        {
          run :=
            {
              d,
              round := i,
              views := v,
              entries := v1,
              rho := a,
              sid := a1,
              «public» := v2
            },
          seed := w,
          i := i1,
          root := w1,
          role := w2,
          dz := w3,
          lower := w4,
          upper := w5,
          deals := v3,
          mine := v4
        } a2 i2 i5 s
    let v5 := deref_mut_back s1
    ok (cont (iter1, good && b, v5))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::hidden_images]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.hidden_images_loop
  (iter : core.ops.range.Range Std.Usize) (d : describe.Description)
  (i : Std.U16) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec transcript.Listed))
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (w : wipe.Wiped (Array Std.U8 32#usize))
  (i1 : Std.U16) (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 64#usize))
  (w3 : wipe.Wiped (Array Std.U8 64#usize))
  (w4 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w5 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (v4 : alloc.vec.Vec Std.U8) (dealt : alloc.vec.Vec Std.U16)
  (a2 : mldsa.ring.Matrix) (good : Bool)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (Bool × (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, good1, out1) => keygen.KeyGen.hidden_images_loop.body d i v v1
      a a1 v2 w i1 w1 w2 w3 w4 w5 v3 v4 dealt a2 iter1 good1 out1)
    (iter, good, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::hidden_images]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.hidden_images
  (self : keygen.KeyGen) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let dealt ← keygen.KeyGen.dealt self
  let r ← group.matrix self.run.rho
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len dealt
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 1#usize
    let i2 ← 64#usize * i1
    let i3 := alloc.vec.Vec.len dealt
    let i4 ← piece.IMAGE
    let i5 ← i4 * i3
    let len ← i2 + i5
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
    let out ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i6 := alloc.vec.Vec.len dealt
    let (good, out1) ←
      keygen.KeyGen.hidden_images_loop { start := 0#usize, «end» := i6 }
        self.run.d self.run.round self.run.views self.run.entries self.run.rho
        self.run.sid self.run.public self.seed self.i self.root self.role
        self.dz self.lower self.upper self.deals self.mine dealt val true out
    if good
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let w ← keygen.KeyGen.opening self
      let s1 := alloc.vec.Vec.deref w
      let w1 ← transcript.Transcript.image_pad self.run self.i s1 len
      let s2 := alloc.vec.Vec.deref w1
      let s3 ← wipe.xor s s2
      let v1 := deref_mut_back s3
      let s4 := alloc.vec.Vec.deref v1
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      ok (core.result.Result.Ok v2)
    else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [ogive::keygen::{ogive::keygen::KeyGen}::third]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.third
  (self : keygen.KeyGen) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let i ← self.i + 1#u16
  let t ← keygen.KeyGen.terms self
  let i1 ← t.n + 1#u16
  let (tags, «private», keys) ← keygen.KeyGen.send_all self i i1
  let r ← keygen.KeyGen.hidden_images { self with upper := keys }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref tags
    let v ← keygen.KeyGen.identifiers { self with upper := keys }
    let s1 := alloc.vec.Vec.deref v
    let v1 ← pack.join s s1
    let s2 := alloc.vec.Vec.deref v1
    let s3 := alloc.vec.Vec.deref val
    let v2 ← pack.join s2 s3
    let s4 := alloc.vec.Vec.deref v2
    let s5 := alloc.vec.Vec.deref «private»
    let v3 ← pack.join s4 s5
    ok (core.result.Result.Ok v3, { self with upper := keys, mine := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with upper := keys })

/-- [ogive::keygen::{ogive::keygen::KeyGen}::fourth]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.fourth
  (self : keygen.KeyGen) :
  Result ((alloc.vec.Vec Std.U8) × keygen.KeyGen)
  := do
  let w ← keygen.KeyGen.opening self
  let s := alloc.vec.Vec.deref w
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
  ok (v1, { self with mine := v })

/-- [ogive::keygen::{ogive::keygen::KeyGen}::receive]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.receive
  (self : keygen.KeyGen) (j : Std.U16) (entry : Slice Std.U8)
  («private» : Slice Std.U8) :
  Result keygen.Received
  := do
  let ct1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «private» { «end» := ext.KEM }
  let x ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «private»
      { start := ext.KEM }
  let i ← self.i - j
  let i1 ← i - 1#u16
  let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
  let «at» ← 64#usize * i2
  let a := self.dz
  let w ← ext.decaps a ct1
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.run.views 2#usize
  let ps ← keygen.pair_secret w a1 j self.i ct1
  let i3 ← «at» + 64#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) entry { start := «at», «end» := i3 }
  let a2 ← keygen.tag ps x
  let s1 ← lift (Array.to_slice a2)
  let holds ← wipe.same s s1
  let w1 ← keygen.padded ps x
  let t ← keygen.KeyGen.terms self
  let w2 ← keygen.pair_key t ps
  ok { holds, seeds := w1, key := w2 }

/-- [ogive::keygen::{ogive::keygen::KeyGen}::receive_all]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.receive_all_loop.body
  (self : keygen.KeyGen) (listed : Slice transcript.Listed)
  («private» : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16)
  (deals : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (keys : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16 ×
    (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (Std.U16 × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec Std.U8))) × (wipe.Wiped (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (failed, deals, keys))
  | some a =>
    let i ← lift (UScalar.cast .U16 a)
    let i1 ← i + 1#u16
    let l ← Slice.index_usize listed a
    let s := alloc.vec.Vec.deref l.entry
    let v ← Slice.index_usize «private» a
    let s1 := alloc.vec.Vec.deref v
    let x ← keygen.KeyGen.receive self i1 s s1
    let i2 ← lift (UScalar.cast .U16 a)
    let i3 ← i2 + 1#u16
    let failed1 ← transcript.first failed i3 x.holds
    let a1 := x.key
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s2
    let deals1 ← alloc.vec.Vec.push deals x.seeds
    ok (cont (iter1, failed1, deals1, v1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::receive_all]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.receive_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (listed : Slice transcript.Listed) («private» : Slice (alloc.vec.Vec Std.U8))
  (failed : Std.U16)
  (deals : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (keys : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (Std.U16 × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) ×
    (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, failed1, deals1, keys1) => keygen.KeyGen.receive_all_loop.body
      self listed «private» iter1 failed1 deals1 keys1)
    (iter, failed, deals, keys)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::receive_all]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.receive_all
  (self : keygen.KeyGen) (listed : Slice transcript.Listed)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U16 × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) ×
    (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len «private»
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let keys ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len «private»
  keygen.KeyGen.receive_all_loop { start := 0#usize, «end» := i2 } self listed
    «private» 0#u16 (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8)))
    keys

/-- [ogive::keygen::{ogive::keygen::KeyGen}::opens_deal]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.opens_deal
  (self : keygen.KeyGen) (j : Std.U16) (seeds : Slice Std.U8) :
  Result Bool
  := do
  transcript.Transcript.opens_deal self.run j self.i seeds

/-- [ogive::keygen::{ogive::keygen::KeyGen}::false_deal]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.false_deal_loop.body
  (self : keygen.KeyGen) (deals : Slice (wipe.Wiped (alloc.vec.Vec Std.U8)))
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
    let w ← Slice.index_usize deals a
    let s := alloc.vec.Vec.deref w
    let b ← keygen.KeyGen.opens_deal self i3 s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::false_deal]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.false_deal_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (deals : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => keygen.KeyGen.false_deal_loop.body self deals
      iter1 failed1)
    (iter, failed)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::false_deal]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.false_deal
  (self : keygen.KeyGen) (deals : Slice (wipe.Wiped (alloc.vec.Vec Std.U8))) :
  Result Std.U16
  := do
  let i := Slice.len deals
  keygen.KeyGen.false_deal_loop { start := 0#usize, «end» := i } self deals
    0#u16

/-- [ogive::keygen::{ogive::keygen::KeyGen}::take_deals]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.take_deals
  (self : keygen.KeyGen) (listed : Slice transcript.Listed)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × keygen.KeyGen)
  := do
  let (failed, deals, keys) ← keygen.KeyGen.receive_all self listed «private»
  let r ← transcript.require failed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref deals
    let i ← keygen.KeyGen.false_deal self s
    let r1 ← transcript.require i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), { self with lower := keys, deals })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::received_len]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.received_len
  (self : keygen.KeyGen) (j : Std.U16) : Result Std.Usize := do
  let t ← keygen.KeyGen.terms self
  transcript.private_len t j self.i

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_received_lens]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.put_received_lens_loop.body
  (self : keygen.KeyGen) (iter : core.ops.range.Range Std.U16)
  (lens : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done lens)
  | some j =>
    let i ← keygen.KeyGen.received_len self j
    let lens1 ← alloc.vec.Vec.push lens i
    ok (cont (iter1, lens1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_received_lens]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.put_received_lens_loop
  (iter : core.ops.range.Range Std.U16) (self : keygen.KeyGen)
  (lens : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, lens1) => keygen.KeyGen.put_received_lens_loop.body self iter1
      lens1)
    (iter, lens)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_received_lens]:
    Source: 'ogive/src/keygen.rs' -/
@[reducible]
def _root_.ogive.keygen.KeyGen.put_received_lens
  (self : keygen.KeyGen) («end» : Std.U16) (lens : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  keygen.KeyGen.put_received_lens_loop { start := 1#u16, «end» } self lens

/-- [ogive::keygen::{ogive::keygen::KeyGen}::senders]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.senders (self : keygen.KeyGen) : Result Std.U16 := do
  if self.run.round = 3#u16
  then ok self.i
  else ok 1#u16

/-- [ogive::keygen::{ogive::keygen::KeyGen}::read_reply]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.read_reply
  (self : keygen.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let t ← keygen.KeyGen.terms self
  let i ← t.n + 1#u16
  let lens ← transcript.Transcript.listed_lens self.run i
  let i1 ← keygen.KeyGen.senders self
  let lens1 ← keygen.KeyGen.put_received_lens self i1 lens
  let s := alloc.vec.Vec.deref lens1
  transcript.split b s Abort.Coordinator

/-- [ogive::keygen::{ogive::keygen::KeyGen}::take]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.take
  (self : keygen.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.KeyGen)
  := do
  let r ← keygen.KeyGen.read_reply self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.i)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) val i1
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref self.mine
    let b1 ← wipe.same s s1
    if b1
    then
      let t ← keygen.KeyGen.terms self
      let n ← lift (core.convert.num.FromUsizeU16.from t.n)
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          (alloc.vec.Vec Std.U8)) val { «end» := n }
      let listed ← transcript.Transcript.all_listed self.run s2
      if self.run.round = 3#u16
      then
        let s3 := alloc.vec.Vec.deref listed
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            (alloc.vec.Vec Std.U8)) val { start := n }
        let (r1, self1) ← keygen.KeyGen.take_deals self s3 s4
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r2, t1) ← transcript.Transcript.close self1.run listed
          ok (r2, { self1 with run := t1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, self1)
      else
        let (r1, t1) ← transcript.Transcript.close self.run listed
        ok (r1, { self with run := t1 })
    else ok (core.result.Result.Err Abort.Coordinator, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::held_seed]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.held_seed
  (self : keygen.KeyGen) (c : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let j ← sets.dealer c
  if j = self.i
  then keygen.KeyGen.dealt_seed self c
  else
    let t ← keygen.KeyGen.terms self
    let v ← transcript.sent t j self.i
    let s := alloc.vec.Vec.deref v
    let «at» ← sets.index s c
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 ← i - 1#usize
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec Std.U8))) self.deals i1
    let s1 := alloc.vec.Vec.deref w
    let i2 ← 32#usize * «at»
    wipe.cut 32#usize s1 i2

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_held_seeds]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.KeyGen.put_held_seeds_loop.body
  (self : keygen.KeyGen) (held : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize held m
    let w ← keygen.KeyGen.held_seed self i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_held_seeds]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.KeyGen.put_held_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (held : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.put_held_seeds_loop.body self held
      iter1 out1)
    (iter, out)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_held_seeds]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.put_held_seeds
  (self : keygen.KeyGen) (held : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len held
  keygen.KeyGen.put_held_seeds_loop { start := 0#usize, «end» := i } self held
    out

/-- [ogive::keygen::{ogive::keygen::KeyGen}::put_keys]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.put_keys
  (self : keygen.KeyGen) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let t ← keygen.KeyGen.terms self
  let b ← describe.Terms.seeded t
  if b
  then ok out
  else
    let w ← keygen.KeyGen.own_root self
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let v := self.lower
    let s1 := alloc.vec.Vec.deref v
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let v1 := self.upper
    let s2 := alloc.vec.Vec.deref v1
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2

/-- [ogive::keygen::{ogive::keygen::KeyGen}::secret]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.secret
  (self : keygen.KeyGen) : Result (wipe.Wiped (alloc.vec.Vec Std.U8)) := do
  let terms ← keygen.KeyGen.terms self
  let i ← record.secret_len terms self.i
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← keygen.KeyGen.put_keys self out
  let s := alloc.vec.Vec.deref terms.blocks
  let v2 ← sets.without s self.i
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← keygen.KeyGen.put_held_seeds self s1 v1
  ok v3

/-- [ogive::keygen::{ogive::keygen::KeyGen}::certify]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.certify
  (self : keygen.KeyGen) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a ← transcript.Transcript.view self.run
  let s := alloc.vec.Vec.deref self.run.public
  let r ← record.read self.run.d a s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 := self.seed
    let w ← keygen.KeyGen.secret self
    let s1 := alloc.vec.Vec.deref w
    let v ← load.close_box a1 val.gid self.i s1
    let boxed ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let s2 := alloc.vec.Vec.deref boxed
    let r1 ← load.open_box a1 val.gid self.i s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref val1
      let r2 ← load.load val self.i s3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 ←
          lift (Array.to_slice (Array.make 3#usize [ 115#u8, 105#u8, 103#u8 ]))
        let f ← keygen.KeyGen.draw self s4
        let rnd ← frame.Framed.secret 32#usize f
        let s5 ←
          lift (Array.to_slice
            (Array.make 7#usize [
              99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
              ]))
        let s6 := alloc.vec.Vec.deref boxed
        let a2 ← record.certified val.gid self.i s6
        let s7 ← lift (Array.to_slice a2)
        let r3 ← describe.identity_sign a1 s5 s7 rnd
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s8 := alloc.vec.Vec.deref boxed
          let s9 := alloc.vec.Vec.deref val2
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

/-- [ogive::keygen::{ogive::keygen::KeyGen}::message]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.message
  (self : keygen.KeyGen) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  match self.run.round with
  | 2#uscalar => keygen.KeyGen.second self
  | 3#uscalar => keygen.KeyGen.third self
  | _ =>
    let (v, self1) ← keygen.KeyGen.fourth self
    ok (core.result.Result.Ok v, self1)

/-- [ogive::keygen::{ogive::keygen::KeyGen}::reply]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.KeyGen.reply
  (self : keygen.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result keygen.Keying Abort)
  := do
  let (r, self1) ← keygen.KeyGen.take self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self1.run.round > 4#u16
    then
      let r1 ← keygen.KeyGen.certify self1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (keygen.Keying.Certified val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.Keying (core.convert.FromSame Abort) residual
    else
      let (r1, self2) ← keygen.KeyGen.message self1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (keygen.Keying.Round self2 val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.Keying (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Keying (core.convert.FromSame Abort) residual

/-- [ogive::keygen::{ogive::keygen::Relay}::new]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Relay Abort)
  := do
  let r ← describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← transcript.Transcript.new val
    ok (core.result.Result.Ok { run := t })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Relay (core.convert.FromSame Abort) residual

/-- [ogive::keygen::{ogive::keygen::Relay}::sent_len]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.sent_len
  (self : keygen.Relay) (j : Std.U16) (l : Std.U16) : Result Std.Usize := do
  transcript.private_len self.run.d.terms j l

/-- [ogive::keygen::{ogive::keygen::Relay}::put_sent_lens]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.Relay.put_sent_lens_loop.body
  (self : keygen.Relay) (j : Std.U16) (iter : core.ops.range.Range Std.U16)
  (lens : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done lens)
  | some l =>
    let i ← keygen.Relay.sent_len self j l
    let lens1 ← alloc.vec.Vec.push lens i
    ok (cont (iter1, lens1))

/-- [ogive::keygen::{ogive::keygen::Relay}::put_sent_lens]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.Relay.put_sent_lens_loop
  (iter : core.ops.range.Range Std.U16) (self : keygen.Relay) (j : Std.U16)
  (lens : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, lens1) => keygen.Relay.put_sent_lens_loop.body self j iter1
      lens1)
    (iter, lens)

/-- [ogive::keygen::{ogive::keygen::Relay}::put_sent_lens]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.put_sent_lens
  (self : keygen.Relay) (j : Std.U16) («end» : Std.U16)
  (lens : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← j + 1#u16
  keygen.Relay.put_sent_lens_loop { start := i, «end» } self j lens

/-- [ogive::keygen::{ogive::keygen::Relay}::receivers]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.receivers
  (self : keygen.Relay) (j : Std.U16) : Result Std.U16 := do
  if self.run.round = 3#u16
  then self.run.d.terms.n + 1#u16
  else j + 1#u16

/-- [ogive::keygen::{ogive::keygen::Relay}::read]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.read
  (self : keygen.Relay) (j : Std.U16) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← transcript.Transcript.listed_len self.run j
  let lens ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.Usize) i
  let i1 ← keygen.Relay.receivers self j
  let lens1 ← keygen.Relay.put_sent_lens self j i1 lens
  let s := alloc.vec.Vec.deref lens1
  transcript.split b s Abort.Nobody

/-- [ogive::keygen::{ogive::keygen::Relay}::read_all]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.Relay.read_all_loop.body
  (self : keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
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
    let r ← keygen.Relay.read self i1 s
    match r with
    | core.result.Result.Ok parts =>
      let out1 ← alloc.vec.Vec.push out parts
      ok (cont (iter1, failed, out1))
    | core.result.Result.Err _ =>
      let i2 ← lift (UScalar.cast .U16 a)
      let i3 ← i2 + 1#u16
      let failed1 ← transcript.first failed i3 false
      ok (cont (iter1, failed1, out))

/-- [ogive::keygen::{ogive::keygen::Relay}::read_all]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.Relay.read_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (failed : Std.U16)
  (out : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (Std.U16 × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, failed1, out1) => keygen.Relay.read_all_loop.body self
      messages iter1 failed1 out1)
    (iter, failed, out)

/-- [ogive::keygen::{ogive::keygen::Relay}::read_all]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.read_all
  (self : keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U16 × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let i := Slice.len messages
  keygen.Relay.read_all_loop { start := 0#usize, «end» := i } self messages
    0#u16 (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8)))

/-- [ogive::keygen::{ogive::keygen::Relay}::fits]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.fits
  (self : keygen.Relay) (j : Std.U16) (message : Slice Std.U8) :
  Result Bool
  := do
  let r ← keygen.Relay.read self j message
  match r with
  | core.result.Result.Ok parts =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts 0#usize
    let s := alloc.vec.Vec.deref v
    transcript.Transcript.passes self.run j s
  | core.result.Result.Err _ => ok false

/-- [ogive::keygen::{ogive::keygen::Relay}::certifies]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.certifies
  (self : keygen.Relay) (gid : Array Std.U8 64#usize) (j : Std.U16)
  (c : Slice Std.U8) :
  Result Bool
  := do
  let i ← record.secret_len self.run.d.terms j
  let len ← i + 64#usize
  let i1 := Slice.len c
  let i2 ← len + ext.SIGNATURE
  if i1 = i2
  then
    let s ← describe.Description.key self.run.d j
    let s1 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
          ]))
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) c
        { «end» := len }
    let a ← record.certified gid j s2
    let s3 ← lift (Array.to_slice a)
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) c
        { start := len }
    describe.identity_verify s s1 s3 s4
  else ok false

/-- [ogive::keygen::{ogive::keygen::Relay}::gid]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.gid
  (self : keygen.Relay) : Result (Array Std.U8 64#usize) := do
  let a ← transcript.Transcript.view self.run
  let s := alloc.vec.Vec.deref self.run.public
  record.key_name self.run.d.did a s

/-- [ogive::keygen::{ogive::keygen::Relay}::takes]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.takes
  (self : keygen.Relay) (j : Std.U16) (message : Slice Std.U8) :
  Result Bool
  := do
  if j < 1#u16
  then ok false
  else
    if j > self.run.d.terms.n
    then ok false
    else
      if self.run.round > 4#u16
      then
        let a ← keygen.Relay.gid self
        keygen.Relay.certifies self a j message
      else keygen.Relay.fits self j message

/-- [ogive::keygen::reply_to]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.reply_to_loop.body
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

/-- [ogive::keygen::reply_to]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.reply_to_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (a : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.reply_to_loop.body parts a iter1 out1)
    (iter, out)

/-- [ogive::keygen::reply_to]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.reply_to
  (all : Slice Std.U8) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (a : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 all
  keygen.reply_to_loop { start := 0#usize, «end» := a } parts a out

/-- [ogive::keygen::replies]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.replies_loop.body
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
    let v ← keygen.reply_to all parts i
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [ogive::keygen::replies]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.replies_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  («private» : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.replies_loop.body all parts «private» iter1
      out1)
    (iter, out)

/-- [ogive::keygen::replies]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.replies
  (all : Slice Std.U8) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  («private» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  keygen.replies_loop { start := 0#usize, «end» := i } all parts «private»
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [ogive::keygen::heads]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.heads_loop.body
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

/-- [ogive::keygen::heads]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.heads_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.heads_loop.body parts iter1 out1)
    (iter, out)

/-- [ogive::keygen::heads]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.heads
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  keygen.heads_loop { start := 0#usize, «end» := i } parts (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8))

/-- [ogive::keygen::{ogive::keygen::Relay}::round]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.round
  (self : keygen.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    keygen.Relay)
  := do
  let i := Slice.len messages
  let i1 ← lift (core.convert.num.FromUsizeU16.from self.run.d.terms.n)
  if i != i1
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    if self.run.round > 4#u16
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let (failed, parts) ← keygen.Relay.read_all self messages
      let r ← transcript.require failed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref parts
        let «public» ← keygen.heads s
        let s1 := alloc.vec.Vec.deref «public»
        let v ← transcript.concat s1
        let s2 := alloc.vec.Vec.deref v
        let s3 := alloc.vec.Vec.deref parts
        let i2 ←
          lift (core.convert.num.FromUsizeBool.from (self.run.round = 3#u16))
        let out ← keygen.replies s2 s3 i2
        let s4 := alloc.vec.Vec.deref «public»
        let listed ← transcript.Transcript.all_listed self.run s4
        let (r1, t) ← transcript.Transcript.close self.run listed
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

/-- [ogive::keygen::{ogive::keygen::Relay}::uncertified]: loop body 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop_body]
def _root_.ogive.keygen.Relay.uncertified_loop.body
  (self : keygen.Relay) (gid : Array Std.U8 64#usize)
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
    let b ← keygen.Relay.certifies self gid i3 s
    let failed1 ← transcript.first failed i1 b
    ok (cont (iter1, failed1))

/-- [ogive::keygen::{ogive::keygen::Relay}::uncertified]: loop 0:
    Source: 'ogive/src/keygen.rs' -/
@[rust_loop]
def _root_.ogive.keygen.Relay.uncertified_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Relay)
  (gid : Array Std.U8 64#usize) (certifications : Slice (alloc.vec.Vec Std.U8))
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => keygen.Relay.uncertified_loop.body self gid
      certifications iter1 failed1)
    (iter, failed)

/-- [ogive::keygen::{ogive::keygen::Relay}::uncertified]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.uncertified
  (self : keygen.Relay) (gid : Array Std.U8 64#usize)
  (certifications : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i := Slice.len certifications
  keygen.Relay.uncertified_loop { start := 0#usize, «end» := i } self gid
    certifications 0#u16

/-- [ogive::keygen::{ogive::keygen::Relay}::finish]:
    Source: 'ogive/src/keygen.rs' -/
def _root_.ogive.keygen.Relay.finish
  (self : keygen.Relay) (certifications : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len certifications
  let i1 ← lift (core.convert.num.FromUsizeU16.from self.run.d.terms.n)
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    if self.run.round != 5#u16
    then ok (core.result.Result.Err Abort.Refused)
    else
      let a ← keygen.Relay.gid self
      let i2 ← keygen.Relay.uncertified self a certifications
      let r ← transcript.require i2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 := alloc.vec.Vec.len self.run.d.bytes
        let i4 ← lift (UScalar.cast .U32 i3)
        let a1 ← lift (core.num.U32.to_le_bytes i4)
        let s ← lift (Array.to_slice a1)
        let s1 := alloc.vec.Vec.deref self.run.d.bytes
        let data ← pack.join s s1
        let a2 ← transcript.Transcript.view self.run
        let s2 ← lift (Array.to_slice a2)
        let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s2
        let s3 := alloc.vec.Vec.deref self.run.public
        let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s3
        let v ← transcript.concat certifications
        let s4 := alloc.vec.Vec.deref v
        let data3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data2 s4
        ok (core.result.Result.Ok data3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end ogive
