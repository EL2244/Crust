-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.Ext
import Rust.GyreHelpedBatch.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::links::{gyre_helped::links::Links}::forget_run]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Links.forget_run_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [gyre_helped::links::{gyre_helped::links::Links}::forget_run]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Links.forget_run_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1) => links.Links.forget_run_loop.body iter1 v1)
    (iter, v)

/-- [gyre_helped::links::{gyre_helped::links::Links}::forget_run]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Links.forget_run (self : links.Links) : Result links.Links := do
  let i := alloc.vec.Vec.len self.run
  let v ← links.Links.forget_run_loop { start := 0#usize, «end» := i } self.run
  ok { self with run := v }

/-- [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Linking}::drop]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Linking.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (alloc.vec.Vec (Array Std.U8 32#usize))) ((alloc.vec.Vec (Array Std.U8
    32#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 i
    let a3 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a2
    let (a4, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v2 i
    let a5 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a4
    let v3 := index_mut_back2 a5
    let v4 := index_mut_back1 a3
    let v5 := index_mut_back a1
    ok (cont (iter1, v5, v4, v3))

/-- [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Linking}::drop]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Linking.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, v3, v4, v5) =>
      links.Linking.Insts.CoreOpsDropDrop.drop_loop.body iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Linking}::drop]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.Insts.CoreOpsDropDrop.drop
  (self : links.Linking) : Result links.Linking := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.fresh
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.coins
  let i := alloc.vec.Vec.len self.sent
  let (v, v1, v2) ←
    links.Linking.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := i } self.sent self.fresh_sent self.lasting
  ok
    {
      self
        with
        own := a,
        fresh := a1,
        coins := a2,
        sent := v,
        fresh_sent := v1,
        lasting := v2
    }

/-- [gyre_helped::links::MOST_PARTIES]
    Source: 'gyre-helped/src/links.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.links.MOST_PARTIES : Std.Usize := 2048#usize

/-- [gyre_helped::links::{gyre_helped::links::Linking}::new]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Linking.new_loop.body
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) keys i
    let i1 := alloc.vec.Vec.len v
    if i1 != ext.KEY_BYTES
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::links::{gyre_helped::links::Linking}::new]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Linking.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => links.Linking.new_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::new]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.new
  (me : Std.Usize) («name» : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (own : Array Std.U8 64#usize)
  (seed : Array Std.U8 32#usize) («private» : Array Std.U8 32#usize) :
  Result (core.result.Result links.Linking wire.Abort)
  := do
  let n := alloc.vec.Vec.len keys
  if n < 2#usize
  then ok (core.result.Result.Err wire.Abort.Rule)
  else
    if n > links.MOST_PARTIES
    then ok (core.result.Result.Err wire.Abort.Rule)
    else
      if me >= n
      then ok (core.result.Result.Err wire.Abort.Rule)
      else
        let ok1 ←
          links.Linking.new_loop { start := 0#usize, «end» := n } keys true
        if ok1
        then
          let v ← ext.kem_key own
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) keys me
          let b ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
          if b
          then ok (core.result.Result.Err wire.Abort.Rule)
          else
            let s ←
              lift (Array.to_slice
                (Array.make 22#usize [
                  103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8,
                  108#u8, 112#u8, 101#u8, 100#u8, 47#u8, 108#u8, 105#u8,
                  110#u8, 107#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8, 115#u8
                  ]))
            let s1 ← lift (Array.to_slice seed)
            let s2 ← lift (Array.to_slice own)
            let s3 ← lift (Array.to_slice «name»)
            let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
            let stream ← hash.stream s s4
            let fresh := Array.repeat 64#usize 0#u8
            let coins := Array.repeat 32#usize 0#u8
            let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut fresh)
            let (stream1, s6) ← hash.Stream.squeeze stream s5
            let (s7, to_slice_mut_back1) ← lift (Array.to_slice_mut coins)
            let (_, s8) ← hash.Stream.squeeze stream1 s7
            let a := Array.repeat 32#usize 0#u8
            let lasting ←
              alloc.vec.from_elem (core.clone.CloneArray 32#usize
                core.clone.CloneU8) a n
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Array Std.U8 32#usize)) lasting me
            let fresh1 := to_slice_mut_back s6
            let coins1 := to_slice_mut_back1 s8
            let _ ←
              Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes) fresh1
            let _ ←
              Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes) coins1
            let a1 := Array.repeat 32#usize 0#u8
            let v2 ←
              alloc.vec.from_elem (core.clone.CloneArray 32#usize
                core.clone.CloneU8) a1 n
            let v3 ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) n
            let a2 := Array.repeat 32#usize 0#u8
            let v4 ←
              alloc.vec.from_elem (core.clone.CloneArray 32#usize
                core.clone.CloneU8) a2 n
            let lasting1 := index_mut_back «private»
            ok (core.result.Result.Ok
              {
                me,
                «name»,
                keys,
                own,
                fresh := fresh1,
                coins := coins1,
                sent := v2,
                fresh_keys := v3,
                fresh_sent := v4,
                lasting := lasting1
              })
        else ok (core.result.Result.Err wire.Abort.Rule)

/-- [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Links}::drop]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Links.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Links}::drop]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Links.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1) => links.Links.Insts.CoreOpsDropDrop.drop_loop.body iter1
      v1)
    (iter, v)

/-- [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Links}::drop]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Links.Insts.CoreOpsDropDrop.drop
  (self : links.Links) : Result links.Links := do
  let i := alloc.vec.Vec.len self.lasting
  let v ←
    links.Links.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := i } self.lasting
  links.Links.forget_run { self with lasting := v }

/-- [gyre_helped::links::link_mac]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.link_mac
  (key1 : Array Std.U8 32#usize) («name» : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (keys : ((Slice Std.U8) × (Slice Std.U8)))
  (ciphertext : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let (s, s1) := keys
  let (sender, receiver) := p
  let i ← lift (UScalar.cast .U32 sender)
  let a ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 receiver)
  let b ← lift (core.num.U32.to_le_bytes i1)
  let s2 ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8
        ]))
  let s3 ← lift (Array.to_slice key1)
  let s4 ← lift (Array.to_slice «name»)
  let s5 ← lift (Array.to_slice a)
  let s6 ← lift (Array.to_slice b)
  let s7 ←
    lift (Array.to_slice
      (Array.make 7#usize [ s3, s4, s5, s6, s, s1, ciphertext ]))
  hash.short s2 s7

/-- [gyre_helped::links::pair_key]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.pair_key
  (label : Slice Std.U8) («name» : Array Std.U8 64#usize) (low : Std.Usize)
  (high : Std.Usize)
  (secrets : ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))) :
  Result (Array Std.U8 32#usize)
  := do
  let (a, a1) := secrets
  let i ← lift (UScalar.cast .U32 low)
  let a2 ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 high)
  let b ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice «name»)
  let s1 ← lift (Array.to_slice a2)
  let s2 ← lift (Array.to_slice b)
  let s3 ← lift (Array.to_slice a)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  hash.short label s5

/-- [gyre_helped::links::ordered]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.ordered
  (label : Slice Std.U8) («name» : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (mine : Array Std.U8 32#usize)
  (theirs : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let (p1, q) := p
  if p1 < q
  then links.pair_key label «name» p1 q (mine, theirs)
  else links.pair_key label «name» q p1 (theirs, mine)

/-- [gyre_helped::links::place]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.place (p : Std.Usize) (q : Std.Usize) : Result Std.Usize := do
  if q < p
  then ok q
  else q - 1#usize

/-- [gyre_helped::links::second_bytes]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.second_bytes (parties : Std.Usize) : Result Std.Usize := do
  let i ← parties - 1#usize
  let i1 ← ext.CIPHERTEXT_BYTES + 32#usize
  i * i1

/-- [gyre_helped::links::{gyre_helped::links::Linking}::third]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Linking.third_loop0.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some p =>
    if p != i
    then
      let i1 ← links.place i p
      let i2 ← ext.CIPHERTEXT_BYTES + 32#usize
      let «at» ← i1 * i2
      let i3 ← «at» + ext.CIPHERTEXT_BYTES
      let ciphertext ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := «at», «end» := i3 }
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v p
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v2 ()
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v i
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v3 ()
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 p
      let mac ← links.link_mac a1 a (p, i) (s, s1) ciphertext
      let s2 ← lift (Array.to_slice mac)
      let i4 ← «at» + ext.CIPHERTEXT_BYTES
      let i5 ← «at» + ext.CIPHERTEXT_BYTES
      let i6 ← i5 + 32#usize
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := i4, «end» := i6 }
      let b ← wire.same s2 s3
      if b
      then ok (cont (iter1, ok1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::links::{gyre_helped::links::Linking}::third]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Linking.third_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (incoming : Slice Std.U8)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => links.Linking.third_loop0.body i a v v1 incoming iter1
      ok2)
    (iter, ok1)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::third]: loop body 1:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Linking.third_loop1.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 32#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, read))
  | some p =>
    if p != i
    then
      if read
      then
        let i1 ← links.place i p
        let i2 ← ext.CIPHERTEXT_BYTES + 32#usize
        let «at» ← i1 * i2
        let i3 ← «at» + ext.CIPHERTEXT_BYTES
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
            { start := «at», «end» := i3 }
        let o1 ← ext.decapsulate a1 s
        match o1 with
        | none => ok (cont (iter1, v1, false))
        | some secret =>
          let s1 ←
            lift (Array.to_slice
              (Array.make 15#usize [
                103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
                112#u8, 101#u8, 100#u8, 47#u8, 114#u8, 117#u8, 110#u8
                ]))
          let a2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) v p
          let a3 ← links.ordered s1 a (i, p) a2 secret
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Array Std.U8 32#usize)) v1 p
          let _ ←
            Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) secret
          let v2 := index_mut_back a3
          ok (cont (iter1, v2, true))
      else ok (cont (iter1, v1, false))
    else ok (cont (iter1, v1, read))

/-- [gyre_helped::links::{gyre_helped::links::Linking}::third]: loop 1:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Linking.third_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (incoming : Slice Std.U8)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (read : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × Bool)
  := do
  loop
    (fun (iter1, v2, read1) => links.Linking.third_loop1.body i a a1 v incoming
      iter1 v2 read1)
    (iter, v1, read)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::third]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.third
  (self : links.Linking) (incoming : Slice Std.U8) :
  Result ((core.result.Result links.Links wire.Abort) × links.Linking)
  := do
  let n := alloc.vec.Vec.len self.keys
  let i := Slice.len incoming
  let i1 ← links.second_bytes n
  if i != i1
  then ok (core.result.Result.Err wire.Abort.Malformed, self)
  else
    let ok1 ←
      links.Linking.third_loop0 { start := 0#usize, «end» := n } self.me
        self.name self.fresh_keys self.lasting incoming true
    if ok1
    then
      let v ←
        alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
          core.clone.CloneU8) self.lasting
      let a := Array.repeat 32#usize 0#u8
      let v1 ←
        alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
          a n
      let (v2, read) ←
        links.Linking.third_loop1 { start := 0#usize, «end» := n } self.me
          self.name self.fresh self.fresh_sent incoming v1 true
      if read
      then
        let s ←
          lift (Array.to_slice
            (Array.make 20#usize [
              103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
              112#u8, 101#u8, 100#u8, 47#u8, 114#u8, 117#u8, 110#u8, 45#u8,
              115#u8, 101#u8, 108#u8, 102#u8
              ]))
        let s1 ← lift (Array.to_slice self.name)
        let s2 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
        let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
        let a1 ← hash.short s s3
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v2 self.me
        let a2 ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) self.own
        let a3 ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) self.fresh
        let v3 := index_mut_back a1
        ok (core.result.Result.Ok { lasting := v, run := v3 },
          { self with own := a2, fresh := a3 })
      else ok (core.result.Result.Err wire.Abort.Malformed, self)
    else ok (core.result.Result.Err wire.Abort.Echo, self)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::coin]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.coin
  (self : links.Linking) (pass : Std.U8) (q : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let peer ←
    if pass = 0#u8
    then
      do
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.keys q
      ok (alloc.vec.Vec.deref v)
    else
      do
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.fresh_keys q
      ok (alloc.vec.Vec.deref v)
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8, 45#u8, 99#u8,
        111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.coins ()
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ pass ]))
  let i ← lift (UScalar.cast .U32 q)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, peer, s3, s4 ]))
  hash.short s s5

/-- [gyre_helped::links::{gyre_helped::links::Linking}::answer]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.answer
  (self : links.Linking) (incoming : Slice Std.U8) (p : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (Bool × links.Linking × (alloc.vec.Vec Std.U8))
  := do
  let i ← links.place self.me p
  let i1 ← ext.KEY_BYTES + ext.CIPHERTEXT_BYTES
  let «at» ← i * i1
  let i2 ← «at» + ext.KEY_BYTES
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) incoming { start := «at», «end» := i2 }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) self.fresh_keys p
  let i3 ← «at» + ext.KEY_BYTES
  let i4 ← «at» + ext.KEY_BYTES
  let i5 ← i4 + ext.CIPHERTEXT_BYTES
  let ciphertext ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) incoming { start := i3, «end» := i5 }
  let o ← ext.decapsulate self.own ciphertext
  match o with
  | none =>
    let v1 := index_mut_back v
    ok (false, { self with fresh_keys := v1 }, out)
  | some s1 =>
    let s2 ←
      lift (Array.to_slice
        (Array.make 16#usize [
          103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8,
          112#u8, 101#u8, 100#u8, 47#u8, 112#u8, 97#u8, 105#u8, 114#u8
          ]))
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) self.sent p
    let a1 ← links.ordered s2 self.name (self.me, p) a s1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) self.lasting p
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let v1 := index_mut_back v
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 p
    let s3 := alloc.vec.Vec.deref v2
    let v3 := index_mut_back1 a1
    let a2 ←
      links.Linking.coin { self with fresh_keys := v1, lasting := v3 } 1#u8 p
    let o1 ← ext.encapsulate s3 a2
    match o1 with
    | none => ok (false, { self with fresh_keys := v1, lasting := v3 }, out)
    | some pair =>
      let (fresh_ct, fresh_secret) := pair
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) self.fresh_sent p
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 self.me
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v4 ()
      let v5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 p
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v5 ()
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v3 p
      let s6 := alloc.vec.Vec.deref fresh_ct
      let mac ← links.link_mac a3 self.name (self.me, p) (s4, s5) s6
      let s7 := alloc.vec.Vec.deref fresh_ct
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
      let s8 ← lift (Array.to_slice mac)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s8
      let v6 := index_mut_back2 fresh_secret
      ok (true,
        { self with fresh_keys := v1, fresh_sent := v6, lasting := v3 }, out2)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::second]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Linking.second_loop.body
  (incoming : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : links.Linking) (out : alloc.vec.Vec Std.U8) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × links.Linking ×
    (alloc.vec.Vec Std.U8) × Bool) (links.Linking × (alloc.vec.Vec Std.U8) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, ok1))
  | some p =>
    if p != self.me
    then
      if ok1
      then
        let (ok2, self1, out1) ← links.Linking.answer self incoming p out
        ok (cont (iter1, self1, out1, ok2))
      else ok (cont (iter1, self, out, false))
    else ok (cont (iter1, self, out, ok1))

/-- [gyre_helped::links::{gyre_helped::links::Linking}::second]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Linking.second_loop
  (iter : core.ops.range.Range Std.Usize) (self : links.Linking)
  (incoming : Slice Std.U8) (out : alloc.vec.Vec Std.U8) (ok1 : Bool) :
  Result (links.Linking × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, self1, out1, ok2) => links.Linking.second_loop.body incoming
      iter1 self1 out1 ok2)
    (iter, self, out, ok1)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::second]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.second
  (self : links.Linking) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    links.Linking)
  := do
  let n := alloc.vec.Vec.len self.keys
  let i := Slice.len incoming
  let i1 ← n - 1#usize
  let i2 ← ext.KEY_BYTES + ext.CIPHERTEXT_BYTES
  let i3 ← i1 * i2
  if i != i3
  then ok (core.result.Result.Err wire.Abort.Malformed, self)
  else
    let i4 ← links.second_bytes n
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let (self1, out1, ok1) ←
      links.Linking.second_loop { start := 0#usize, «end» := n } self incoming
        out true
    if ok1
    then ok (core.result.Result.Ok out1, self1)
    else ok (core.result.Result.Err wire.Abort.Malformed, self1)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::first]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.Linking.first_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U8) × Bool) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v4, out, ok1))
  | some q =>
    if q != i
    then
      if ok1
      then
        let v5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v q
        let s := alloc.vec.Vec.deref v5
        let a4 ←
          links.Linking.coin
            {
              me := i,
              «name» := a,
              keys := v,
              own := a1,
              fresh := a2,
              coins := a3,
              sent := v4,
              fresh_keys := v1,
              fresh_sent := v2,
              lasting := v3
            } 0#u8 q
        let o1 ← ext.encapsulate s a4
        match o1 with
        | none => ok (cont (iter1, v4, out, false))
        | some p =>
          let (ciphertext, secret) := p
          let s1 := alloc.vec.Vec.deref ciphertext
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Array Std.U8 32#usize)) v4 q
          let v6 := index_mut_back secret
          ok (cont (iter1, v6, out1, true))
      else ok (cont (iter1, v4, out, false))
    else ok (cont (iter1, v4, out, ok1))

/-- [gyre_helped::links::{gyre_helped::links::Linking}::first]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.Linking.first_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U8) ×
    Bool)
  := do
  loop
    (fun (iter1, v5, out1, ok2) => links.Linking.first_loop.body i a v a1 a2 a3
      v2 v3 v4 iter1 v5 out1 ok2)
    (iter, v1, out, ok1)

/-- [gyre_helped::links::{gyre_helped::links::Linking}::first]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.Linking.first
  (self : links.Linking) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    links.Linking)
  := do
  let n := alloc.vec.Vec.len self.keys
  let out ← ext.kem_key self.fresh
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) self.fresh_keys self.me
  let v1 := index_mut_back v
  let (v2, out1, ok1) ←
    links.Linking.first_loop { start := 0#usize, «end» := n } self.me 
      self.name self.keys self.own self.fresh self.coins self.sent v1
      self.fresh_sent self.lasting out true
  if ok1
  then
    ok (core.result.Result.Ok out1, { self with sent := v2, fresh_keys := v1 })
  else
    ok (core.result.Result.Err wire.Abort.Rule,
      { self with sent := v2, fresh_keys := v1 })

/-- [gyre_helped::links::route_second]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.route_second_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some p =>
    if ok1
    then
      let v ← Slice.index_usize replies p
      let i := alloc.vec.Vec.len v
      let i1 ← links.second_bytes n
      let i2 ← «from» + i1
      ok (cont (iter1, i = i2))
    else ok (cont (iter1, false))

/-- [gyre_helped::links::route_second]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.route_second_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => links.route_second_loop0.body replies «from» n iter1
      ok2)
    (iter, ok1)

/-- [gyre_helped::links::route_second]: loop body 2:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.route_second_loop1_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (each : Std.Usize) (q : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some p =>
    if p != q
    then
      let i ← links.place p q
      let i1 ← i * each
      let «at» ← «from» + i1
      let v ← Slice.index_usize replies p
      let i2 ← «at» + each
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := «at», «end» := i2 }
      let to1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «to» s
      ok (cont (iter1, to1))
    else ok (cont (iter1, «to»))

/-- [gyre_helped::links::route_second]: loop 2:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.route_second_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (each : Std.Usize) (q : Std.Usize) («to» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, to1) => links.route_second_loop1_loop0.body replies «from»
      each q iter1 to1)
    (iter, «to»)

/-- [gyre_helped::links::route_second]: loop body 1:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.route_second_loop1.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let i ← links.second_bytes n
    let «to» := alloc.vec.Vec.with_capacity Std.U8 i
    let to1 ←
      links.route_second_loop1_loop0 { start := 0#usize, «end» := n } replies
        «from» each q «to»
    let out1 ← alloc.vec.Vec.push out to1
    ok (cont (iter1, out1))

/-- [gyre_helped::links::route_second]: loop 1:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.route_second_loop1
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (each : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => links.route_second_loop1.body replies «from» n each
      iter1 out1)
    (iter, out)

/-- [gyre_helped::links::route_second]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.route_second
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) wire.Abort)
  := do
  let n := Slice.len replies
  let each ← ext.CIPHERTEXT_BYTES + 32#usize
  let ok1 ←
    links.route_second_loop0 { start := 0#usize, «end» := n } replies «from» n
      true
  if ok1
  then
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) n
    let out1 ←
      links.route_second_loop1 { start := 0#usize, «end» := n } replies «from»
        n each out
    ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::links::first_bytes]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.first_bytes (parties : Std.Usize) : Result Std.Usize := do
  let i ← parties - 1#usize
  let i1 ← i * ext.CIPHERTEXT_BYTES
  ext.KEY_BYTES + i1

/-- [gyre_helped::links::route_first]: loop body 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.route_first_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some p =>
    if ok1
    then
      let v ← Slice.index_usize replies p
      let i := alloc.vec.Vec.len v
      let i1 ← links.first_bytes n
      let i2 ← «from» + i1
      ok (cont (iter1, i = i2))
    else ok (cont (iter1, false))

/-- [gyre_helped::links::route_first]: loop 0:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.route_first_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => links.route_first_loop0.body replies «from» n iter1
      ok2)
    (iter, ok1)

/-- [gyre_helped::links::route_first]: loop body 2:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.route_first_loop1_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (q : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some p =>
    if p != q
    then
      let i ← «from» + ext.KEY_BYTES
      let i1 ← links.place p q
      let i2 ← i1 * ext.CIPHERTEXT_BYTES
      let «at» ← i + i2
      let v ← Slice.index_usize replies p
      let i3 ← «from» + ext.KEY_BYTES
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := «from», «end» := i3 }
      let to1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «to» s
      let v1 ← Slice.index_usize replies p
      let i4 ← «at» + ext.CIPHERTEXT_BYTES
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := «at», «end» := i4 }
      let to2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 to1 s1
      ok (cont (iter1, to2))
    else ok (cont (iter1, «to»))

/-- [gyre_helped::links::route_first]: loop 2:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.route_first_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (q : Std.Usize)
  («to» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, to1) => links.route_first_loop1_loop0.body replies «from» q
      iter1 to1)
    (iter, «to»)

/-- [gyre_helped::links::route_first]: loop body 1:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.links.route_first_loop1.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let i ← n - 1#usize
    let i1 ← ext.KEY_BYTES + ext.CIPHERTEXT_BYTES
    let i2 ← i * i1
    let «to» := alloc.vec.Vec.with_capacity Std.U8 i2
    let to1 ←
      links.route_first_loop1_loop0 { start := 0#usize, «end» := n } replies
        «from» q «to»
    let out1 ← alloc.vec.Vec.push out to1
    ok (cont (iter1, out1))

/-- [gyre_helped::links::route_first]: loop 1:
    Source: 'gyre-helped/src/links.rs' -/
@[rust_loop]
def _root_.gyre_helped.links.route_first_loop1
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => links.route_first_loop1.body replies «from» n iter1
      out1)
    (iter, out)

/-- [gyre_helped::links::route_first]:
    Source: 'gyre-helped/src/links.rs' -/
def _root_.gyre_helped.links.route_first
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) wire.Abort)
  := do
  let n := Slice.len replies
  let ok1 ←
    links.route_first_loop0 { start := 0#usize, «end» := n } replies «from» n
      true
  if ok1
  then
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) n
    let out1 ←
      links.route_first_loop1 { start := 0#usize, «end» := n } replies «from» n
        out
    ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err wire.Abort.Malformed)

/-- Trait implementation: [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Links}]
    Source: 'gyre-helped/src/links.rs' -/
@[reducible]
def _root_.gyre_helped.links.Links.Insts.CoreOpsDropDrop : core.ops.drop.Drop links.Links := {
  drop := links.Links.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [gyre_helped::links::{impl core::ops::drop::Drop for gyre_helped::links::Linking}]
    Source: 'gyre-helped/src/links.rs' -/
@[reducible]
def _root_.gyre_helped.links.Linking.Insts.CoreOpsDropDrop : core.ops.drop.Drop links.Linking := {
  drop := links.Linking.Insts.CoreOpsDropDrop.drop
}

end gyre_helped
