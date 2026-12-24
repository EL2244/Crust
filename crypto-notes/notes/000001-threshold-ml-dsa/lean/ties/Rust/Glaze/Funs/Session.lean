-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.AllocSrcVecMod
import Rust.Glaze.Funs.Comb
import Rust.Glaze.Funs.CoreSrcArrayEquality
import Rust.Glaze.Funs.CoreSrcOption
import Rust.Glaze.Funs.CoreSrcSliceCmp
import Rust.Glaze.Funs.CoreSrcTuple
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Fips
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Key
import Rust.Glaze.Funs.Latent
import Rust.Glaze.Funs.Link
import Rust.Glaze.Funs.List
import Rust.Glaze.Funs.Nonce
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Ring
import Rust.Glaze.Funs.Rotation
import Rust.Glaze.Funs.Score
import Rust.Glaze.Funs.Steer
import Rust.Glaze.Funs.Tables
import Rust.Glaze.Funs.Tree
import Rust.Glaze.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::session::{impl core::ops::drop::Drop for glaze::session::Key}::drop]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Key.Insts.CoreOpsDropDrop.drop
  (self : session.Key) : Result session.Key := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  ok { self with share := v, pairs := v1 }

/-- [glaze::session::DEPTH]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.glaze.session.DEPTH : Result Std.Usize := 1#usize <<< 17#i32

/-- [glaze::session::{impl core::clone::Clone for glaze::session::Abort}::clone]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Abort.Insts.CoreCloneClone.clone
  (self : session.Abort) : Result session.Abort := do
  ok self

/-- Trait implementation: [glaze::session::{impl core::clone::Clone for glaze::session::Abort}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Abort.Insts.CoreCloneClone : core.clone.Clone session.Abort := {
  clone := session.Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze::session::{impl core::marker::Copy for glaze::session::Abort}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Abort.Insts.CoreMarkerCopy : core.marker.Copy session.Abort := {
  cloneInst := session.Abort.Insts.CoreCloneClone
}

/-- [glaze::session::{impl core::fmt::Debug for glaze::session::Abort}::fmt]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Abort.Insts.CoreFmtDebug.fmt
  (self : session.Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | session.Abort.Malformed =>
    core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | session.Abort.Coordinator =>
    core.fmt.Formatter.write_str f (Rust.toStr "Coordinator")
  | session.Abort.Party __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Party") __self_01
  | session.Abort.Nobody => core.fmt.Formatter.write_str f (Rust.toStr "Nobody")
  | session.Abort.Key => core.fmt.Formatter.write_str f (Rust.toStr "Key")

/-- Trait implementation: [glaze::session::{impl core::fmt::Debug for glaze::session::Abort}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Abort.Insts.CoreFmtDebug : core.fmt.Debug session.Abort := {
  fmt := session.Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [glaze::session::{impl core::marker::StructuralPartialEq for glaze::session::Abort}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Abort.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq session.Abort := {
}

/-- [glaze::session::{impl core::cmp::PartialEq<glaze::session::Abort> for glaze::session::Abort}::eq]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : session.Abort) (other : session.Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | session.Abort.Malformed => ok true
    | session.Abort.Coordinator => ok true
    | session.Abort.Party __self_0 =>
      match other with
      | session.Abort.Malformed => ok true
      | session.Abort.Coordinator => ok true
      | session.Abort.Party __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | session.Abort.Nobody => ok true
      | session.Abort.Key => ok true
    | session.Abort.Nobody => ok true
    | session.Abort.Key => ok true
  else ok false

/-- Trait implementation: [glaze::session::{impl core::cmp::PartialEq<glaze::session::Abort> for glaze::session::Abort}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
impl_def session.Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq
  session.Abort session.Abort := {
  eq := session.Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default
    session.Abort.Insts.CoreCmpPartialEqAbort
}

/-- [glaze::session::{impl core::cmp::Eq for glaze::session::Abort}::assert_fields_are_eq]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : session.Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze::session::{impl core::cmp::Eq for glaze::session::Abort}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Abort.Insts.CoreCmpEq : core.cmp.Eq session.Abort := {
  partialEqInst := session.Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := session.Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze::session::digest]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.digest
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← draw.labelled label parts
  mldsa.keccak.Xof.digest64 x

/-- [glaze::session::key_name]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.key_name
  («public» : fips.Public) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref «public».pk
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  session.digest (Rust.toStr "glaze/pool-group") s1

/-- [glaze::session::group_digest]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.group_digest
  (g : session.Group) : Result (Array Std.U8 64#usize) := do
  session.key_name g.public

/-- [glaze::session::{glaze::session::Group}::row]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.row (self : session.Group) : Result params.Row := do
  ok self.row

/-- [glaze::session::{glaze::session::Group}::derived]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.derived
  (self : session.Group) : Result params.Derived := do
  ok self.derived

/-- [glaze::session::{glaze::session::Group}::public]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.public (self : session.Group) : Result fips.Public := do
  ok self.public

/-- [glaze::session::{glaze::session::Group}::steering]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.steering
  (self : session.Group) : Result steer.Table := do
  ok self.steering

/-- [glaze::session::{glaze::session::Group}::samplers]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.samplers
  (self : session.Group) : Result nonce.Samplers := do
  ok self.samplers

/-- [glaze::session::{glaze::session::Group}::proof]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.proof
  (self : session.Group) : Result glaze_proof.params.Params := do
  ok self.proof

/-- [glaze::session::{glaze::session::Group}::per_block]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.per_block
  (self : session.Group) : Result Std.Usize := do
  ok self.per_block

/-- [glaze::session::{glaze::session::Group}::centre]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.centre
  (self : session.Group) :
  Result (Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  ok self.centre

/-- [glaze::session::{glaze::session::Group}::name]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.impl.name
  (self : session.Group) : Result (Option (Array Std.U8 65#usize)) := do
  ok self.name

/-- [glaze::session::equal_keys]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.equal_keys_loop.body
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [glaze::session::equal_keys]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.equal_keys_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (b : Array Std.U8 32#usize) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => session.equal_keys_loop.body a b iter1 differ1)
    (iter, differ)

/-- [glaze::session::equal_keys]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.equal_keys
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) : Result Std.U8 := do
  let differ ←
    session.equal_keys_loop { start := 0#usize, «end» := 32#usize } a b 0#u8
  ok (UScalar.cast_fromBool .U8 (differ = 0#u8))

/-- [glaze::session::repeats]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.repeats_loop.body
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (me : Std.Usize) (key1 : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i ← Slice.index_usize set j
    if i != me
    then
      let i1 ← Slice.index_usize set j
      let i2 := Slice.len pairs
      if i1 < i2
      then
        let i3 ← Slice.index_usize set j
        let a ← Slice.index_usize pairs i3
        let i4 ← session.equal_keys a key1
        let found1 ← lift (found ||| i4)
        ok (cont (iter1, found1))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [glaze::session::repeats]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.repeats_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (me : Std.Usize) (key1 : Array Std.U8 32#usize) (found : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, found1) => session.repeats_loop.body pairs set me key1 iter1
      found1)
    (iter, found)

/-- [glaze::session::repeats]:
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.repeats
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (me : Std.Usize) (count : Std.Usize) (key1 : Array Std.U8 32#usize) :
  Result Std.U8
  := do
  session.repeats_loop { start := 0#usize, «end» := count } pairs set me key1
    0#u8

/-- [glaze::session::pairs_apart]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pairs_apart_loop.body
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize) (weak : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weak)
  | some i =>
    let i1 ← Slice.index_usize set i
    if i1 != me
    then
      let i2 ← Slice.index_usize set i
      let i3 := Slice.len pairs
      if i2 < i3
      then
        let i4 ← Slice.index_usize set i
        let a := Array.repeat 32#usize 0#u8
        let a1 ← Slice.index_usize pairs i4
        let i5 ← session.equal_keys a1 a
        let i6 ← Slice.index_usize set i
        let a2 ← Slice.index_usize pairs i6
        let i7 ← session.repeats pairs set me i a2
        let i8 ← lift (i5 ||| i7)
        let weak1 ← lift (weak ||| i8)
        ok (cont (iter1, weak1))
      else ok (cont (iter1, weak))
    else ok (cont (iter1, weak))

/-- [glaze::session::pairs_apart]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pairs_apart_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (me : Std.Usize) (weak : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, weak1) => session.pairs_apart_loop.body pairs set me iter1
      weak1)
    (iter, weak)

/-- [glaze::session::pairs_apart]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.pairs_apart
  (pairs : Slice (Array Std.U8 32#usize)) (set : Slice Std.Usize)
  (me : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len set
  let weak ←
    session.pairs_apart_loop { start := 0#usize, «end» := i } pairs set me 0#u8
  ct.open core.core.marker.CopyBool (weak = 0#u8)

/-- [glaze::session::own_apart]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.own_apart_loop.body
  (pairs : Slice (Array Std.U8 32#usize)) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weak : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weak)
  | some j =>
    if j != me
    then
      let a ← Slice.index_usize pairs j
      let a1 ← Slice.index_usize pairs me
      let i ← session.equal_keys a a1
      let weak1 ← lift (weak ||| i)
      ok (cont (iter1, weak1))
    else ok (cont (iter1, weak))

/-- [glaze::session::own_apart]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.own_apart_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (me : Std.Usize) (weak : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, weak1) => session.own_apart_loop.body pairs me iter1 weak1)
    (iter, weak)

/-- [glaze::session::own_apart]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.own_apart
  (pairs : Slice (Array Std.U8 32#usize)) (me : Std.Usize) : Result Bool := do
  let i := Slice.len pairs
  if me >= i
  then ok false
  else
    let a := Array.repeat 32#usize 0#u8
    let a1 ← Slice.index_usize pairs me
    let weak ← session.equal_keys a1 a
    let i1 := Slice.len pairs
    let weak1 ←
      session.own_apart_loop { start := 0#usize, «end» := i1 } pairs me weak
    ct.open core.core.marker.CopyBool (weak1 = 0#u8)

/-- [glaze::session::share_fits]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.share_fits
  (row : params.Row) (key1 : session.Key) : Result Bool := do
  let i := alloc.vec.Vec.len key1.share
  let i1 := alloc.vec.Vec.len key1.tested.rest.x
  if i != i1
  then ok false
  else
    let s := alloc.vec.Vec.deref key1.share
    let s1 := alloc.vec.Vec.deref key1.tested.rest.x
    let i2 ← list.differences s s1
    let s2 := alloc.vec.Vec.deref key1.share
    let b ← list.long s2
    let s3 := alloc.vec.Vec.deref key1.share
    let s4 := alloc.vec.Vec.deref key1.tested.rest.x
    let b1 ← list.bare s3 s4
    ct.open core.core.marker.CopyBool (¬ ((b || ((row.n = row.t) && (i2 !=
      0#i64))) || b1))

/-- [glaze::session::step::ENGINE]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.step.ENGINE : Std.U8 := 0#u8

/-- [glaze::session::step::START]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.step.START : Std.U8 := 1#u8

/-- [glaze::session::step::CHECK]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.step.CHECK : Std.U8 := 2#u8

/-- [glaze::session::step::COMMIT]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.step.COMMIT : Std.U8 := 3#u8

/-- [glaze::session::step::SCORE]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.step.SCORE : Std.U8 := 4#u8

/-- [glaze::session::step::PROVE]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.step.PROVE : Std.U8 := 5#u8

/-- [glaze::session::hedge]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.hedge
  (key1 : session.Key) (step : Std.U8) (request : Slice Std.U8)
  (fresh : Slice Std.U8) :
  Result draw.Draw
  := do
  let i := alloc.vec.Vec.len key1.pairs
  let own ←
    if key1.id < i
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) key1.pairs key1.id
    else ok (Array.repeat 32#usize 0#u8)
  let s ← lift (Array.to_slice own)
  let s1 ← lift (Array.to_slice key1.group)
  let i1 ← lift (UScalar.cast .U16 key1.id)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s4 ←
    lift (Array.to_slice
      (Array.make 6#usize [ s, s1, s2, s3, request, fresh ]))
  draw.Draw.new (Rust.toStr "glaze/hedge") s4

/-- [glaze::session::SEED]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.glaze.session.SEED : Result Std.Usize := 1#usize <<< 10#i32

/-- [glaze::session::hedged]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.hedged
  (key1 : session.Key) (step : Std.U8) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice fresh)
  let d ← session.hedge key1 step request s
  let (a, _) ← draw.Draw.key d
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [glaze::session::{glaze::session::Coins}::new]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Coins.new
  (pool : Array Std.U8 32#usize) (set : alloc.vec.Vec Std.Usize)
  (party : Std.Usize) (group : Array Std.U8 64#usize) (chain : Std.Usize)
  (far : Std.U64) («name» : Option (Array Std.U8 65#usize))
  (shares : alloc.vec.Vec session.Coin) :
  Result session.Coins
  := do
  ok { pool, set, party, group, chain, far, «name», shares }

/-- [glaze::session::{glaze::session::Coins}::pool]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Coins.impl.pool
  (self : session.Coins) : Result (Array Std.U8 32#usize) := do
  ok self.pool

/-- [glaze::session::toss_of]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.toss_of
  (seed : Array Std.U8 64#usize) (party : Std.Usize) (attempt : Std.Usize) :
  Result latent.Toss
  := do
  let s ← lift (Array.to_slice seed)
  let i ← lift (UScalar.cast .U64 party)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let i1 ← lift (UScalar.cast .U64 attempt)
  let a1 ← lift (core.num.U64.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/toss-out") s3
  let (i2, d1) ← draw.Draw.below d 32#u64
  let i3 ← lift (UScalar.cast .Usize i2)
  let (i4, _) ← draw.Draw.below d1 32#u64
  let i5 ← lift (UScalar.cast .Usize i4)
  ok { shift := i3, shift2 := i5 }

/-- [glaze::session::link_challenge]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.link_challenge
  (seed : Array Std.U8 64#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/link") s1
  let i ← params.P
  let (i1, d1) ← draw.Draw.below d i
  let f ← glaze_proof.field.Fp.new i1
  let i2 ← params.P
  let (i3, d2) ← draw.Draw.below d1 i2
  let f1 ← glaze_proof.field.Fp.new i3
  let i4 ← params.P
  let (i5, d3) ← draw.Draw.below d2 i4
  let f2 ← glaze_proof.field.Fp.new i5
  let i6 ← params.P
  let (i7, _) ← draw.Draw.below d3 i6
  let f3 ← glaze_proof.field.Fp.new i7
  ok (Array.make 4#usize [ f, f1, f2, f3 ])

/-- [glaze::session::inverse_mod_q]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.inverse_mod_q_loop.body
  (base : Std.U32) (e : Std.U32) (acc : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if e > 0#u32
  then
    let i ← lift (e &&& 1#u32)
    let acc1 ← if i = 1#u32
               then mldsa.ring.mul acc base
               else ok acc
    let base1 ← mldsa.ring.mul base base
    let e1 ← e >>> 1#i32
    ok (cont (base1, e1, acc1))
  else ok (done acc)

/-- [glaze::session::inverse_mod_q]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.inverse_mod_q_loop
  (base : Std.U32) (e : Std.U32) (acc : Std.U32) : Result Std.U32 := do
  loop
    (fun (base1, e1, acc1) => session.inverse_mod_q_loop.body base1 e1 acc1)
    (base, e, acc)

/-- [glaze::session::inverse_mod_q]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.inverse_mod_q (x : Std.I64) : Result Std.U32 := do
  let base ← mldsa.ring.reduce_signed x
  let e ← mldsa.ring.Q - 2#u32
  session.inverse_mod_q_loop base e 1#u32

/-- [glaze::session::cell_pad]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.cell_pad_loop.body
  (bits : Std.U32) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.U16) (b : Array Std.U8 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.U16) × (Array Std.U8 2#usize)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (d1, s1) ← draw.Draw.fill d s
    let b1 := to_slice_mut_back s1
    let i ← lift (core.num.U16.from_le_bytes b1)
    let i1 ← 1#u16 <<< bits
    let i2 ← i1 - 1#u16
    let i3 ← lift (i &&& i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, d1, out1, b1))

/-- [glaze::session::cell_pad]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.cell_pad_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32) (d : draw.Draw)
  (out : alloc.vec.Vec Std.U16) (b : Array Std.U8 2#usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, d1, out1, b1) => session.cell_pad_loop.body bits iter1 d1 out1
      b1)
    (iter, d, out, b)

/-- [glaze::session::cell_pad]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.cell_pad
  (pool : Array Std.U8 32#usize) (party : Std.Usize) (block : Std.Usize)
  (seed : Array Std.U8 32#usize) (attempt : Std.Usize) (k : Std.Usize)
  (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ← lift (Array.to_slice pool)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let i1 ← lift (UScalar.cast .U16 block)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice seed)
  let i2 ← lift (UScalar.cast .U64 attempt)
  let a2 ← lift (core.num.U64.to_le_bytes i2)
  let s4 ← lift (Array.to_slice a2)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/cell-pad") s5
  let i3 ← k * 256#usize
  let out := alloc.vec.Vec.with_capacity Std.U16 i3
  let b := Array.repeat 2#usize 0#u8
  let i4 ← k * 256#usize
  session.cell_pad_loop { start := 0#usize, «end» := i4 } bits d out b

/-- [glaze::session::pair_mask]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pair_mask_loop0_loop0.body
  (b : Array Std.U8 10#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Std.U64) (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Array.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 8#usize * i
    let i4 ← i2 <<< i3
    let low1 ← lift (low ||| i4)
    let i5 ← 5#usize + i
    let i6 ← Array.index_usize b i5
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← 8#usize * i
    let i9 ← i7 <<< i8
    let high1 ← lift (high ||| i9)
    ok (cont (iter1, low1, high1))

/-- [glaze::session::pair_mask]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pair_mask_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 10#usize)
  (low : Std.U64) (high : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, low1, high1) => session.pair_mask_loop0_loop0.body b iter1
      low1 high1)
    (iter, low, high)

/-- [glaze::session::pair_mask]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pair_mask_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I64) (b : Array Std.U8 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.I64) × (Array Std.U8 10#usize)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (d1, s1) ← draw.Draw.fill d s
    let b1 := to_slice_mut_back s1
    let (low, high) ←
      session.pair_mask_loop0_loop0 { start := 0#usize, «end» := 5#usize } b1
        0#u64 0#u64
    let i ← mldsa.ring.reduce high
    let i1 ← 1#u64 <<< 40#i32
    let i2 ← mldsa.ring.reduce i1
    let i3 ← mldsa.ring.mul i i2
    let i4 ← mldsa.ring.reduce low
    let i5 ← mldsa.ring.add i3 i4
    let i6 ← lift (UScalar.hcast .I64 i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, d1, out1, b1))

/-- [glaze::session::pair_mask]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pair_mask_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.I64) (b : Array Std.U8 10#usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, d1, out1, b1) => session.pair_mask_loop0.body iter1 d1 out1
      b1)
    (iter, d, out, b)

/-- [glaze::session::pair_mask]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.pair_mask
  (key1 : Array Std.U8 32#usize) (content : Array Std.U8 64#usize)
  (attempt : Std.Usize) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let s ← lift (Array.to_slice key1)
  let s1 ← lift (Array.to_slice content)
  let i ← lift (UScalar.cast .U64 attempt)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/mask") s3
  let i1 ← l * 256#usize
  let out := alloc.vec.Vec.with_capacity Std.I64 i1
  let b := Array.repeat 10#usize 0#u8
  let i2 ← l * 256#usize
  session.pair_mask_loop0 { start := 0#usize, «end» := i2 } d out b

/-- [glaze::session::pack_bits]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pack_bits_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (acc : Std.U128) (n : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32))
  := do
  if n >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 acc)
    let out1 ← alloc.vec.Vec.push out i
    let acc1 ← acc >>> 8#i32
    let n1 ← n - 8#u32
    ok (cont (out1, acc1, n1))
  else ok (done (out, acc, n))

/-- [glaze::session::pack_bits]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pack_bits_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (acc : Std.U128) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (out1, acc1, n1) => session.pack_bits_loop0_loop0.body out1 acc1 n1)
    (out, acc, n)

/-- [glaze::session::pack_bits]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pack_bits_loop0.body
  (bits : Std.U32) (iter : core.slice.iter.Iter Std.U64)
  (out : alloc.vec.Vec Std.U8) (acc : Std.U128) (n : Std.U32) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec Std.U8)
    × Std.U128 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done (out, acc, n))
  | some v =>
    let i ← lift (UScalar.cast .U128 v)
    let i1 ← i <<< n
    let acc1 ← lift (acc ||| i1)
    let n1 ← n + bits
    let (out1, acc2, n2) ← session.pack_bits_loop0_loop0 out acc1 n1
    ok (cont (iter1, out1, acc2, n2))

/-- [glaze::session::pack_bits]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pack_bits_loop0
  (iter : core.slice.iter.Iter Std.U64) (bits : Std.U32)
  (out : alloc.vec.Vec Std.U8) (acc : Std.U128) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, n1) => session.pack_bits_loop0.body bits iter1
      out1 acc1 n1)
    (iter, out, acc, n)

/-- [glaze::session::pack_bits]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.pack_bits
  (vals : Slice Std.U64) (bits : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      vals
  let (out1, acc, n) ← session.pack_bits_loop0 iter bits out 0#u128 0#u32
  if n > 0#u32
  then let i ← lift (UScalar.cast .U8 acc)
       alloc.vec.Vec.push out1 i
  else ok out1

/-- [glaze::session::unpack_bits]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.unpack_bits_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.U32) (acc : Std.U128) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.U32 × Std.Usize) (Std.U128 × Std.U32 ×
    Std.Usize))
  := do
  if n < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 <<< n
    let acc1 ← lift (acc ||| i2)
    let at1 ← «at» + 1#usize
    let n1 ← n + 8#u32
    ok (cont (acc1, n1, at1))
  else ok (done (acc, n, «at»))

/-- [glaze::session::unpack_bits]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.unpack_bits_loop0_loop0
  (b : Slice Std.U8) (bits : Std.U32) (acc : Std.U128) (n : Std.U32)
  («at» : Std.Usize) :
  Result (Std.U128 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (acc1, n1, at1) => session.unpack_bits_loop0_loop0.body b bits acc1 n1
      at1)
    (acc, n, «at»)

/-- [glaze::session::unpack_bits]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.unpack_bits_loop0.body
  (b : Slice Std.U8) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) (acc : Std.U128) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.U128 × Std.U32 × Std.Usize) ((alloc.vec.Vec Std.U64) ×
    Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc))
  | some _ =>
    let (acc1, n1, at1) ← session.unpack_bits_loop0_loop0 b bits acc n «at»
    let i ← 1#u128 <<< bits
    let i1 ← i - 1#u128
    let i2 ← lift (acc1 &&& i1)
    let i3 ← lift (UScalar.cast .U64 i2)
    let out1 ← alloc.vec.Vec.push out i3
    let acc2 ← acc1 >>> bits
    let n2 ← n1 - bits
    ok (cont (iter1, out1, acc2, n2, at1))

/-- [glaze::session::unpack_bits]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.unpack_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.U32)
  (out : alloc.vec.Vec Std.U64) (acc : Std.U128) (n : Std.U32)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.U128)
  := do
  loop
    (fun (iter1, out1, acc1, n1, at1) => session.unpack_bits_loop0.body b bits
      iter1 out1 acc1 n1 at1)
    (iter, out, acc, n, «at»)

/-- [glaze::session::unpack_bits]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.unpack_bits
  (b : Slice Std.U8) (bits : Std.U32) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len b
  let i1 ← lift (UScalar.cast .Usize bits)
  let i2 ← count * i1
  let i3 ← core.num.Usize.div_ceil i2 8#usize
  if i != i3
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity Std.U64 count
    let (out1, acc) ←
      session.unpack_bits_loop0 { start := 0#usize, «end» := count } b bits out
        0#u128 0#u32 0#usize
    if acc != 0#u128
    then ok none
    else ok (some out1)

/-- [glaze::session::FP_BYTES]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze.session.FP_BYTES : Std.Usize := 6#usize

/-- [glaze::session::put_fp]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.put_fp
  (out : alloc.vec.Vec Std.U8) (x : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← glaze_proof.field.Fp.to_u64 x
  let a ← lift (core.num.U64.to_le_bytes i)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := session.FP_BYTES }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [glaze::session::put_fps]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.put_fps_loop.body
  (x : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let out1 ← session.put_fp out f
    ok (cont (iter1, out1))

/-- [glaze::session::put_fps]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.put_fps_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.put_fps_loop.body x iter1 out1)
    (iter, out)

/-- [glaze::session::put_fps]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.put_fps
  (out : alloc.vec.Vec Std.U8) (x : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  session.put_fps_loop { start := 0#usize, «end» := i } out x

/-- [glaze::session::put_digests]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.put_digests_loop.body
  (x : Slice (Array Std.U8 64#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize x i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze::session::put_digests]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.put_digests_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.put_digests_loop.body x iter1 out1)
    (iter, out)

/-- [glaze::session::put_digests]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.put_digests
  (out : alloc.vec.Vec Std.U8) (x : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  session.put_digests_loop { start := 0#usize, «end» := i } out x

/-- [glaze::session::{glaze::session::Reader<'a>}::new]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.new (b : Slice Std.U8) : Result session.Reader := do
  ok { b, «at» := 0#usize }

/-- [glaze::session::{glaze::session::Reader<'a>}::take]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.take
  (self : session.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) session.Abort) × session.Reader)
  := do
  let i := Slice.len self.b
  let i1 ← i - self.at
  if i1 < n
  then ok (core.result.Result.Err session.Abort.Malformed, self)
  else
    let i2 ← self.at + n
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) self.b { start := self.at, «end» := i2 }
    let i3 ← self.at + n
    ok (core.result.Result.Ok s, { self with «at» := i3 })

/-- [glaze::session::{glaze::session::Reader<'a>}::array]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.array
  (K : Std.Usize) (self : session.Reader) :
  Result ((core.result.Result (Array Std.U8 K) session.Abort) × session.Reader)
  := do
  let a := Array.repeat K 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let (r, self1) ← session.Reader.take self K
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let a1 := to_slice_mut_back s1
    ok (core.result.Result.Ok a1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 K) (core.convert.FromSame session.Abort) residual
    ok (r1, self1)

/-- [glaze::session::{glaze::session::Reader<'a>}::u16]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.u16
  (self : session.Reader) :
  Result ((core.result.Result Std.U16 session.Abort) × session.Reader)
  := do
  let (r, self1) ← session.Reader.array 2#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U16.from_le_bytes val)
    ok (core.result.Result.Ok i, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U16 (core.convert.FromSame session.Abort) residual
    ok (r1, self1)

/-- [glaze::session::{glaze::session::Reader<'a>}::u32]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.u32
  (self : session.Reader) :
  Result ((core.result.Result Std.U32 session.Abort) × session.Reader)
  := do
  let (r, self1) ← session.Reader.array 4#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U32.from_le_bytes val)
    ok (core.result.Result.Ok i, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame session.Abort) residual
    ok (r1, self1)

/-- [glaze::session::{glaze::session::Reader<'a>}::arrays]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Reader.arrays_loop.body
  {K : Std.Usize} (self : session.Reader) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 K))) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array Std.U8
    K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, out))
  | some i =>
    let a := Array.repeat K 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← i * K
    let i2 ← i + 1#usize
    let i3 ← i2 * K
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [glaze::session::{glaze::session::Reader<'a>}::arrays]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Reader.arrays_loop
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : session.Reader) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 K)) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array Std.U8 K)))
  := do
  loop
    (fun (iter1, out1) => session.Reader.arrays_loop.body self b iter1 out1)
    (iter, out)

/-- [glaze::session::{glaze::session::Reader<'a>}::arrays]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.arrays
  (K : Std.Usize) (self : session.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 K)) session.Abort) ×
    session.Reader)
  := do
  let i ← n * K
  let (r, self1) ← session.Reader.take self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity (Array Std.U8 K) n
    let (s, i1, out1) ←
      session.Reader.arrays_loop { start := 0#usize, «end» := n } self1 val out
    ok (core.result.Result.Ok out1, { b := s, «at» := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U8 K)) (core.convert.FromSame session.Abort)
        residual
    ok (r1, self1)

/-- [glaze::session::{glaze::session::Reader<'a>}::parties]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Reader.parties_loop.body
  (self : session.Reader) (all : alloc.vec.Vec (Array Std.U8 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, out))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        2#usize)) all i
    let i1 ← lift (core.num.U16.from_le_bytes a)
    let i2 ← lift (UScalar.cast .Usize i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [glaze::session::{glaze::session::Reader<'a>}::parties]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Reader.parties_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Reader)
  (all : alloc.vec.Vec (Array Std.U8 2#usize)) (out : alloc.vec.Vec Std.Usize)
  :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1) => session.Reader.parties_loop.body self all iter1 out1)
    (iter, out)

/-- [glaze::session::{glaze::session::Reader<'a>}::parties]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.parties
  (self : session.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.Usize) session.Abort) ×
    session.Reader)
  := do
  let (r, self1) ← session.Reader.arrays 2#usize self n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity Std.Usize n
    let (s, i, out1) ←
      session.Reader.parties_loop { start := 0#usize, «end» := n } self1 val
        out
    ok (core.result.Result.Ok out1, { b := s, «at» := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.Usize) (core.convert.FromSame session.Abort)
        residual
    ok (r1, self1)

/-- [glaze::session::{glaze::session::Reader<'a>}::fps]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Reader.fps_loop.body
  (self : session.Reader) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    glaze_proof.field.Fp) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self.b, self.at, out, below))
  | some i =>
    let a := Array.repeat 8#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := session.FP_BYTES }
    let i1 ← i * session.FP_BYTES
    let i2 ← i + 1#usize
    let i3 ← i2 * session.FP_BYTES
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := index_mut_back s2
    let x ← lift (core.num.U64.from_le_bytes a1)
    let i4 ← params.P
    let f ← glaze_proof.field.Fp.new x
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1, below && (x < i4)))

/-- [glaze::session::{glaze::session::Reader<'a>}::fps]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Reader.fps_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Reader)
  (b : Slice Std.U8) (out : alloc.vec.Vec glaze_proof.field.Fp) (below : Bool)
  :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec glaze_proof.field.Fp) ×
    Bool)
  := do
  loop
    (fun (iter1, out1, below1) => session.Reader.fps_loop.body self b iter1
      out1 below1)
    (iter, out, below)

/-- [glaze::session::{glaze::session::Reader<'a>}::fps]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.fps
  (self : session.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec glaze_proof.field.Fp)
    session.Abort) × session.Reader)
  := do
  let i ← n * session.FP_BYTES
  let (r, self1) ← session.Reader.take self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity glaze_proof.field.Fp n
    let (s, i1, out1, below) ←
      session.Reader.fps_loop { start := 0#usize, «end» := n } self1 val out
        true
    if below
    then ok (core.result.Result.Ok out1, { b := s, «at» := i1 })
    else
      ok (core.result.Result.Err session.Abort.Malformed,
        { b := s, «at» := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec glaze_proof.field.Fp) (core.convert.FromSame
        session.Abort) residual
    ok (r1, self1)

/-- [glaze::session::{glaze::session::Reader<'a>}::done]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Reader.done
  (self : session.Reader) :
  Result (core.result.Result Unit session.Abort)
  := do
  let i := Slice.len self.b
  if self.at = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err session.Abort.Malformed)

/-- [glaze::session::{glaze::session::Group}::cells_bytes]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.cells_bytes (self : session.Group) : Result Std.Usize := do
  let i ← params.Format.k self.row.format
  let i1 ← i * 256#usize
  let i2 ← lift (UScalar.cast .Usize self.row.cell_bits)
  let i3 ← i1 * i2
  i3 / 8#usize

/-- [glaze::session::{glaze::session::Group}::response_bytes]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Group.response_bytes
  (self : session.Group) : Result Std.Usize := do
  let i ← params.Format.l self.row.format
  let i1 ← i * 256#usize
  let i2 ← i1 * 23#usize
  i2 / 8#usize

/-- [glaze::session::{impl core::ops::drop::Drop for glaze::session::Pool}::drop]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.Insts.CoreOpsDropDrop.drop
  (self : session.Pool) : Result session.Pool := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.toss_secret
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.check_secret
  match self.link with
  | session.Link.Started =>
    ok { self with toss_secret := a, check_secret := a1 }
  | session.Link.Echoed =>
    ok { self with toss_secret := a, check_secret := a1 }
  | session.Link.Tossed _ _ _ =>
    ok { self with toss_secret := a, check_secret := a1 }
  | session.Link.Opened _ _ _ =>
    ok { self with toss_secret := a, check_secret := a1 }
  | session.Link.Committed a2 a3 v share salt a4 =>
    let share1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) share
    let salt1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) salt
    ok
      {
        self
          with
          toss_secret := a,
          check_secret := a1,
          link := (session.Link.Committed a2 a3 v share1 salt1 a4)
      }
  | session.Link.Settling _ _ _ _ =>
    ok { self with toss_secret := a, check_secret := a1 }
  | session.Link.Ready => ok { self with toss_secret := a, check_secret := a1 }

/-- Trait implementation: [glaze::session::{impl core::ops::drop::Drop for glaze::session::Key}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Key.Insts.CoreOpsDropDrop : core.ops.drop.Drop session.Key := {
  drop := session.Key.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::session::{impl zeroize::Zeroize for glaze::session::Coin}::zeroize]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Coin.Insts.ZeroizeZeroize.zeroize
  (self : session.Coin) : Result session.Coin := do
  let f ←
    zeroize.Zeroize.Blanket.zeroize
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes self.e
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mu
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.key
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.macs
  ok { e := f, mu := a, key := a1, macs := a2 }

/-- Trait implementation: [glaze::session::{impl zeroize::Zeroize for glaze::session::Coin}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Coin.Insts.ZeroizeZeroize : zeroize.Zeroize session.Coin := {
  zeroize := session.Coin.Insts.ZeroizeZeroize.zeroize
}

/-- [glaze::session::{impl core::ops::drop::Drop for glaze::session::Coin}::drop]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Coin.Insts.CoreOpsDropDrop.drop
  (self : session.Coin) : Result session.Coin := do
  session.Coin.Insts.ZeroizeZeroize.zeroize self

/-- Trait implementation: [glaze::session::{impl core::ops::drop::Drop for glaze::session::Coin}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Coin.Insts.CoreOpsDropDrop : core.ops.drop.Drop session.Coin := {
  drop := session.Coin.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::session::{glaze::session::Pool}::blame]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.blame
  (self : session.Pool) (place : Std.Usize) : Result session.Abort := do
  if place = self.place
  then ok session.Abort.Coordinator
  else
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.set place
    ok (session.Abort.Party i)

/-- [glaze::session::{glaze::session::Pool}::wipe]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.wipe_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : session.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Pool)
    session.Pool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        latent.Fixed) self.fixed k
    let f1 ← latent.Fixed.Insts.ZeroizeZeroize.zeroize f
    let (c, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        session.Coin) self.coins k
    let c1 ← session.Coin.Insts.ZeroizeZeroize.zeroize c
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.salts
    let (v1, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v k
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back2 v2
    let z := deref_mut_back v3
    let v4 := index_mut_back1 c1
    let v5 := index_mut_back f1
    ok (cont (iter1, { self with coins := v4, fixed := v5, salts := z }))

/-- [glaze::session::{glaze::session::Pool}::wipe]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.wipe_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Pool) :
  Result session.Pool
  := do
  loop
    (fun (iter1, self1) => session.Pool.wipe_loop.body iter1 self1)
    (iter, self)

/-- [glaze::session::{glaze::session::Pool}::wipe]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.wipe
  (self : session.Pool) (b : Std.Usize) (per_block : Std.Usize) :
  Result session.Pool
  := do
  let i ← b * per_block
  let i1 ← b + 1#usize
  let i2 ← i1 * per_block
  let self1 ← session.Pool.wipe_loop { start := i, «end» := i2 } self
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
      self1.block_seeds
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U8 32#usize)) v b
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) a
  let v1 := index_mut_back a1
  let z := deref_mut_back v1
  ok { self1 with block_seeds := z }

/-- Trait implementation: [glaze::session::{impl core::ops::drop::Drop for glaze::session::Pool}]
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.Pool.Insts.CoreOpsDropDrop : core.ops.drop.Drop session.Pool := {
  drop := session.Pool.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::session::block_context]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.block_context
  (pool : Array Std.U8 32#usize) (party : Std.Usize) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice pool)
  let c ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let c1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 c s1
  let i1 ← lift (UScalar.cast .U16 block)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 c1 s2

/-- [glaze::session::argue]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.argue
  (g : session.Group) (_shift : Std.I64) (st : glaze_proof.relation.Statement)
  (pre : glaze_proof.relation.Pre) (radius : Std.U32)
  (block : Array Std.U8 32#usize) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) glaze_proof.proof.Fail)
  := do
  glaze_proof.proof.prove g.proof st pre radius block seed

/-- [glaze::session::pre_of]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pre_of_loop0.body
  (f : latent.Fixed) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    257#usize)) (latent.Fixed × (Array Std.I32 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, a))
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) f.a t
    let i1 ← lift (IScalar.cast .I32 i)
    let a1 ← Array.update a t i1
    ok (cont (iter1, a1))

/-- [glaze::session::pre_of]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pre_of_loop0
  (iter : core.ops.range.Range Std.Usize) (f : latent.Fixed)
  (a : Array Std.I32 257#usize) :
  Result (latent.Fixed × (Array Std.I32 257#usize))
  := do
  loop
    (fun (iter1, a1) => session.pre_of_loop0.body f iter1 a1)
    (iter, a)

/-- [glaze::session::pre_of]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.pre_of_loop1.body
  (tested : key.Tested) (iter : core.ops.range.Range Std.Usize)
  (kappa : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let i ← Array.index_usize tested.kappa t
    let i1 ← lift (IScalar.cast .I32 i)
    let a ← Array.update kappa t i1
    ok (cont (iter1, a))

/-- [glaze::session::pre_of]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.pre_of_loop1
  (iter : core.ops.range.Range Std.Usize) (tested : key.Tested)
  (kappa : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, kappa1) => session.pre_of_loop1.body tested iter1 kappa1)
    (iter, kappa)

/-- [glaze::session::pre_of]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.pre_of
  (f : latent.Fixed) (tested : key.Tested) (coin : session.Coin) :
  Result glaze_proof.relation.Pre
  := do
  let a := Array.repeat 257#usize 0#i32
  let (f1, a1) ←
    session.pre_of_loop0 { start := 0#usize, «end» := 257#usize } f a
  let kappa := Array.repeat 128#usize 0#i32
  let kappa1 ←
    session.pre_of_loop1 { start := 0#usize, «end» := 128#usize } tested kappa
  let i ← lift (UScalar.cast .U8 f1.j)
  let i1 ← lift (UScalar.cast .U8 f1.j2)
  ok
    {
      a := a1,
      kappa := kappa1,
      index := i,
      index_top := i1,
      e := coin.e,
      mu := coin.mu
    }

/-- [glaze::session::challenge_i8]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.challenge_i8_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    256#usize)) (Array Std.I8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← lift (IScalar.cast .I8 i1)
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [glaze::session::challenge_i8]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.challenge_i8_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (out : Array Std.I8 256#usize) :
  Result (Array Std.I8 256#usize)
  := do
  loop
    (fun (iter1, out1) => session.challenge_i8_loop.body c iter1 out1)
    (iter, out)

/-- [glaze::session::challenge_i8]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.challenge_i8
  (c : Array Std.I64 256#usize) : Result (Array Std.I8 256#usize) := do
  let out := Array.repeat 256#usize 0#i8
  session.challenge_i8_loop { start := 0#usize, «end» := 256#usize } c out

/-- [glaze::session::{glaze::session::Public}::new]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Public.new
  (g : session.Group) (pool : Array Std.U8 32#usize) (toss : session.Checked)
  (party : Std.Usize) (b : Std.Usize) (k : Std.Usize)
  (c : Array Std.I64 256#usize) :
  Result session.Public
  := do
  let i ← b * g.per_block
  let gk ← i + k
  let shifts ← session.toss_of toss.seed party gk
  let i1 ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let i2 ← lift (UScalar.cast .U64 gk)
  let a1 ← session.challenge_i8 c
  let s ← lift (Array.to_slice toss.seed)
  let r ← rotation.Rotation.expand s party gk
  let v ← rotation.Rotation.rounded r
  let i3 ← lift (UScalar.cast .U8 shifts.shift)
  let i4 ← lift (UScalar.cast .U8 shifts.shift2)
  let v1 ← session.block_context pool party b
  ok
    {
      party := a,
      attempt := i2,
      challenge := a1,
      rotation := v,
      shifts := (Array.make 2#usize [ i3, i4 ]),
      link := toss.lambda,
      context := v1
    }

/-- [glaze::session::{glaze::session::Signer}::new]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.new
  (group : alloc.sync.Arc session.Group) (key1 : session.Key) :
  Result session.Signer
  := do
  ok { group, key := key1, coins := none, pool := none, last_pool := none }

/-- [glaze::session::{glaze::session::Signer}::shift]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.shift (self : session.Signer) : Result Std.I64 := do
  ok 0#i64

/-- [glaze::session::{glaze::session::Signer}::key]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.impl.key (self : session.Signer) : Result session.Key := do
  ok self.key

/-- [glaze::session::{glaze::session::Signer}::take_coins]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.take_coins
  (self : session.Signer) (coins : session.Coins) : Result session.Signer := do
  ok { self with coins := (some coins) }

/-- [glaze::session::{glaze::session::Pool}::retire]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.retire
  (self : session.Pool) (g : session.Group) (block : Std.Usize) :
  Result ((core.result.Result Unit session.Abort) × session.Pool)
  := do
  if block >= self.blocks
  then ok (core.result.Result.Err session.Abort.Coordinator, self)
  else
    let b := core.option.Option.is_none self.toss
    if b
    then ok (core.result.Result.Err session.Abort.Coordinator, self)
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          session.Block) self.state block
      let v := index_mut_back session.Block.Used
      let self1 ← session.Pool.wipe { self with state := v } block g.per_block
      ok (core.result.Result.Ok (), self1)

/-- [glaze::session::{glaze::session::Signer}::retire]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.retire
  (self : session.Signer) (block : Std.Usize) :
  Result ((core.result.Result Unit session.Abort) × session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.retire p g block
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::listed]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.listed
  (list1 : Option list.List) (row : params.Row) (set : Slice Std.Usize) :
  Result Bool
  := do
  match list1 with
  | none => ok (row.number = 0#u8)
  | some list2 => list.List.serves list2 row set

/-- [glaze::session::{glaze::session::Signer}::key_fits]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.key_fits (self : session.Signer) : Result Bool := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← params.Format.l g.row.format
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i1 ← params.Format.k g1.row.format
  let polys ← i + i1
  let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let a ← session.group_digest g2
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.key.group a
  if b
  then
    let g3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let s := alloc.vec.Vec.deref self.key.set
    let b1 ← session.listed self.key.list g3.row s
    if b1
    then
      let g4 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      if self.key.tested.row = g4.row.number
      then
        let g5 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
        let b2 := core.option.Option.is_some g5.name
        let g6 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
        let b3 ← params.Row.centred g6.row
        if b2 = b3
        then
          let g7 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
          let a1 ← key.three_variances g7.derived
          let p ← Array.index_usize a1 1#usize
          let b4 ←
            Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
              core.cmp.PartialEqI64 self.key.tested.wide p
          if b4
          then
            let g8 ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
            let a2 ← key.draw_variances g8.derived
            let b5 ←
              core.array.equality.PartialEqArray.eq
                (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqI64
                core.cmp.PartialEqI64) self.key.tested.variances a2
            if b5
            then
              let g9 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
              let g10 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
              let b6 ←
                Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
                  core.cmp.PartialEqI64 self.key.tested.bound (g9.derived.m0,
                  g10.derived.b)
              if b6
              then
                let g11 ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    self.group
                let i2 ← params.Format.l g11.row.format
                if self.key.tested.l = i2
                then
                  let i3 := alloc.vec.Vec.len self.key.tested.rest.x
                  if i3 = polys
                  then
                    let i4 := alloc.vec.Vec.len self.key.share
                    if i4 = polys
                    then
                      let i5 := alloc.vec.Vec.len self.key.pairs
                      let g12 ←
                        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                          self.group
                      if i5 = g12.row.n
                      then
                        if self.key.scale = self.key.tested.rest.scale
                        then
                          if self.key.scale > 0#i64
                          then ok (self.key.scale < params.Q)
                          else ok false
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [glaze::session::{glaze::session::Signer}::coins_fit]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.coins_fit
  (self : session.Signer) (id : Array Std.U8 32#usize) (count : Std.Usize) :
  Result (core.result.Result Unit session.Abort)
  := do
  match self.coins with
  | none => ok (core.result.Result.Err session.Abort.Coordinator)
  | some held =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let far ← comb.far g.derived.level g1.derived.window
    if held.party != self.key.id
    then ok (core.result.Result.Err session.Abort.Key)
    else
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 held.group
          self.key.group
      if b
      then ok (core.result.Result.Err session.Abort.Key)
      else
        let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
        if held.chain != g2.row.chain
        then ok (core.result.Result.Err session.Abort.Key)
        else
          if held.far != far
          then ok (core.result.Result.Err session.Abort.Key)
          else
            let g3 ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
            let b1 ←
              core.cmp.PartialEq.ne.trait_default
                (core.option.Option.Insts.CoreCmpPartialEqOption
                (Array.Insts.CoreCmpPartialEqArray 65#usize
                core.cmp.PartialEqU8)) held.name g3.name
            if b1
            then ok (core.result.Result.Err session.Abort.Key)
            else
              let b2 ←
                core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                  held.pool id
              if b2
              then ok (core.result.Result.Err session.Abort.Coordinator)
              else
                let b3 ←
                  alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqUsize
                    held.set self.key.set
                if b3
                then ok (core.result.Result.Err session.Abort.Coordinator)
                else
                  let i := alloc.vec.Vec.len held.shares
                  if i != count
                  then ok (core.result.Result.Err session.Abort.Coordinator)
                  else
                    if count = 0#usize
                    then ok (core.result.Result.Err session.Abort.Coordinator)
                    else
                      let b4 ←
                        core.option.Option.Insts.CoreCmpPartialEqOption.eq
                          (Array.Insts.CoreCmpPartialEqArray 32#usize
                          core.cmp.PartialEqU8) self.last_pool (some id)
                      if b4
                      then
                        ok (core.result.Result.Err session.Abort.Coordinator)
                      else ok (core.result.Result.Ok ())

/-- [glaze::session::commit_leaf]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.commit_leaf
  (g : session.Group) (context : Slice Std.U8) (place : Std.Usize)
  (seed : Array Std.U8 32#usize) (pre : glaze_proof.relation.Pre)
  (d : draw.Draw) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize))) ×
    draw.Draw)
  := do
  let r ← glaze_proof.proof.leaf g.proof context seed pre
  match r with
  | core.result.Result.Ok values =>
    let salt ← alloc.vec.from_elem core.clone.CloneU8 0#u8 g.proof.salt_bytes
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut salt)
    let (d1, s1) ← draw.Draw.fill d s
    let i ← lift (UScalar.cast .U64 place)
    let s2 := alloc.vec.Vec.deref values
    let salt1 := deref_mut_back s1
    let s3 := alloc.vec.Vec.deref salt1
    let leaf ← glaze_proof.proof.leaf_digest g.proof context i s2 s3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    ok (some (salt1, leaf), d1)
  | core.result.Result.Err _ => ok (none, d)

/-- [glaze::session::commit_blocks]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.commit_blocks_loop0.body
  (key1 : session.Key) (iter : core.ops.range.Range Std.Usize)
  (kappa_half : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (session.Key × (Array Std.I32 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key1, kappa_half))
  | some t =>
    let i ← Array.index_usize key1.tested.kappa t
    let i1 ← lift (IScalar.cast .I32 i)
    let a ← Array.update kappa_half t i1
    ok (cont (iter1, a))

/-- [glaze::session::commit_blocks]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.commit_blocks_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : session.Key)
  (kappa_half : Array Std.I32 128#usize) :
  Result (session.Key × (Array Std.I32 128#usize))
  := do
  loop
    (fun (iter1, kappa_half1) => session.commit_blocks_loop0.body key1 iter1
      kappa_half1)
    (iter, kappa_half)

/-- [glaze::session::commit_blocks]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.commit_blocks_loop1.body
  (g : session.Group) (key1 : session.Key) (id : Array Std.U8 32#usize)
  (kappa_half : Array Std.I32 128#usize)
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize))
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × Bool) (draw.Draw × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, seeds, digests, fit))
  | some b =>
    if fit
    then
      let (s, d1) ← draw.Draw.key d
      let v ← session.block_context id key1.id b
      let s1 := alloc.vec.Vec.deref v
      let r ← glaze_proof.proof.block_commit g.proof s1 s kappa_half
      let (digests1, fit1) ←
        match r with
        | core.result.Result.Ok c =>
          do
          let digests2 ← alloc.vec.Vec.push digests c
          ok (digests2, true)
        | core.result.Result.Err _ => ok (digests, false)
      let seeds1 ← alloc.vec.Vec.push seeds s
      ok (cont (iter1, d1, seeds1, digests1, fit1))
    else ok (cont (iter1, d, seeds, digests, false))

/-- [glaze::session::commit_blocks]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.commit_blocks_loop1
  (iter : core.ops.range.Range Std.Usize) (g : session.Group)
  (key1 : session.Key) (id : Array Std.U8 32#usize) (d : draw.Draw)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize))
  (kappa_half : Array Std.I32 128#usize)
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) (fit : Bool) :
  Result (draw.Draw × (alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, d1, seeds1, digests1, fit1) =>
      session.commit_blocks_loop1.body g key1 id kappa_half iter1 d1 seeds1
      digests1 fit1)
    (iter, d, seeds, digests, fit)

/-- [glaze::session::commit_blocks]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.commit_blocks
  (g : session.Group) (key1 : session.Key) (id : Array Std.U8 32#usize)
  (blocks : Std.Usize) (d : draw.Draw)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result ((Option (alloc.vec.Vec (Array Std.U8 64#usize))) × draw.Draw ×
    (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let kappa_half := Array.repeat 128#usize 0#i32
  let (key2, kappa_half1) ←
    session.commit_blocks_loop0 { start := 0#usize, «end» := 128#usize } key1
      kappa_half
  let digests := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) blocks
  let (d1, seeds1, digests1, fit) ←
    session.commit_blocks_loop1 { start := 0#usize, «end» := blocks } g key2 id
      d seeds kappa_half1 digests true
  if fit
  then ok (some digests1, d1, seeds1)
  else ok (none, d1, seeds1)

/-- [glaze::session::{glaze::session::Pool}::new]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (fixed1 : alloc.vec.Vec latent.Fixed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec latent.Fixed)) (draw.Draw × (alloc.vec.Vec latent.Fixed)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, fixed1))
  | some _ =>
    let (f, d1) ← latent.fix d
    let fixed2 ← alloc.vec.Vec.push fixed1 f
    ok (cont (iter1, d1, fixed2))

/-- [glaze::session::{glaze::session::Pool}::new]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.new_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (fixed1 : alloc.vec.Vec latent.Fixed) :
  Result (draw.Draw × (alloc.vec.Vec latent.Fixed))
  := do
  loop
    (fun (iter1, d1, fixed2) => session.Pool.new_loop0.body iter1 d1 fixed2)
    (iter, d, fixed1)

/-- [glaze::session::{glaze::session::Pool}::new]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.new_loop1.body
  (g : session.Group) (i : Std.Usize) (t : key.Tested)
  (id : Array Std.U8 32#usize) (coins : alloc.vec.Vec session.Coin)
  (fixed1 : alloc.vec.Vec latent.Fixed)
  (block_seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize))
  (salts : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (Array Std.U8 64#usize)) × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) × Bool) (draw.Draw × (alloc.vec.Vec (Array Std.U8
    64#usize)) × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, leaves, salts, fit))
  | some k =>
    if fit
    then
      let b ← k / g.per_block
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          latent.Fixed) fixed1 k
      let c ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          session.Coin) coins k
      let pre ← session.pre_of f t c
      let context ← session.block_context id i b
      let s := alloc.vec.Vec.deref context
      let i1 ← k % g.per_block
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          block_seeds
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v b
      let (o1, d1) ← session.commit_leaf g s i1 a pre d
      match o1 with
      | none => ok (cont (iter1, d1, leaves, salts, false))
      | some p =>
        let (salt, leaf) := p
        let leaves1 ← alloc.vec.Vec.push leaves leaf
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) salts
        let v2 ← alloc.vec.Vec.push v1 salt
        let salts1 := deref_mut_back v2
        ok (cont (iter1, d1, leaves1, salts1, true))
    else ok (cont (iter1, d, leaves, salts, false))

/-- [glaze::session::{glaze::session::Pool}::new]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.new_loop1
  (iter : core.ops.range.Range Std.Usize) (g : session.Group) (i : Std.Usize)
  (t : key.Tested) (id : Array Std.U8 32#usize)
  (coins : alloc.vec.Vec session.Coin) (d : draw.Draw)
  (fixed1 : alloc.vec.Vec latent.Fixed)
  (block_seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize))
  (salts : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (fit : Bool) :
  Result (draw.Draw × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × Bool)
  := do
  loop
    (fun (iter1, d1, leaves1, salts1, fit1) => session.Pool.new_loop1.body g i
      t id coins fixed1 block_seeds iter1 d1 leaves1 salts1 fit1)
    (iter, d, leaves, salts, fit)

/-- [glaze::session::{glaze::session::Pool}::new]: loop body 2:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.new_loop2.body
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec session.Block)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    session.Block)) (alloc.vec.Vec session.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some _ =>
    let state1 ← alloc.vec.Vec.push state session.Block.Fresh
    ok (cont (iter1, state1))

/-- [glaze::session::{glaze::session::Pool}::new]: loop 2:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.new_loop2
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec session.Block)
  :
  Result (alloc.vec.Vec session.Block)
  := do
  loop
    (fun (iter1, state1) => session.Pool.new_loop2.body iter1 state1)
    (iter, state)

/-- [glaze::session::{glaze::session::Pool}::new]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.new
  (g : session.Group) (key1 : session.Key) (id : Array Std.U8 32#usize)
  (set : alloc.vec.Vec Std.Usize) (place : Std.Usize) (blocks : Std.Usize)
  (coins : alloc.vec.Vec session.Coin) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result session.Pool session.Abort)
  := do
  let count := alloc.vec.Vec.len coins
  let i ← lift (UScalar.cast .U16 key1.id)
  let me ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice id)
  let s2 ← lift (Array.to_slice me)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/pool") s3
  let fixed1 := alloc.vec.Vec.with_capacity latent.Fixed count
  let (d1, fixed2) ←
    session.Pool.new_loop0 { start := 0#usize, «end» := count } d fixed1
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) blocks
  let block_seeds ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) block_seeds
  let (o, d2, v2) ← session.commit_blocks g key1 id blocks d1 v1
  match o with
  | none => ok (core.result.Result.Err session.Abort.Nobody)
  | some digests =>
    let leaves ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
        core.clone.CloneU8) digests
    let v3 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) count
    let salts ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes))) v3
    let block_seeds1 := deref_mut_back v2
    let (d3, leaves1, salts1, fit) ←
      session.Pool.new_loop1 { start := 0#usize, «end» := count } g key1.id
        key1.tested id coins d2 fixed2 block_seeds1 leaves salts true
    if fit
    then
      let s4 := alloc.vec.Vec.deref leaves1
      let tree1 ← tree.Tree.new s4
      let (toss_secret, d4) ← draw.Draw.key d3
      let s5 ← lift (Array.to_slice id)
      let s6 ← lift (Array.to_slice me)
      let s7 ← lift (Array.to_slice toss_secret)
      let s8 ← lift (Array.to_slice (Array.make 3#usize [ s5, s6, s7 ]))
      let a ← session.digest (Rust.toStr "glaze/toss-commit") s8
      let toss_commit ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
      let (check_secret, _) ← draw.Draw.key d4
      let s9 ← lift (Array.to_slice id)
      let s10 ← lift (Array.to_slice me)
      let s11 ← lift (Array.to_slice check_secret)
      let s12 ← lift (Array.to_slice (Array.make 3#usize [ s9, s10, s11 ]))
      let a1 ← session.digest (Rust.toStr "glaze/check-toss-commit") s12
      let check_commit ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
      let state := alloc.vec.Vec.with_capacity session.Block blocks
      let state1 ←
        session.Pool.new_loop2 { start := 0#usize, «end» := blocks } state
      ok (core.result.Result.Ok
        {
          id,
          set,
          place,
          blocks,
          coins,
          fixed := fixed2,
          block_seeds := block_seeds1,
          block_digests := digests,
          salts := salts1,
          tree := tree1,
          toss_secret,
          toss_commit,
          check_secret,
          check_commit,
          roots := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
          toss_commits := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
          check_commits := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
          link := session.Link.Started,
          toss := none,
          state := state1
        })
    else ok (core.result.Result.Err session.Abort.Nobody)

/-- [glaze::session::place_of]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.place_of_loop.body
  (set : Slice Std.Usize) (party : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 := Slice.len set
  if i < i1
  then
    let i2 ← Slice.index_usize set i
    if i2 != party
    then let i3 ← i + 1#usize
         ok (cont i3)
    else ok (done i)
  else ok (done i)

/-- [glaze::session::place_of]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.place_of_loop
  (set : Slice Std.Usize) (party : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => session.place_of_loop.body set party i1)
    i

/-- [glaze::session::place_of]:
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.place_of
  (set : Slice Std.Usize) (party : Std.Usize) : Result Std.Usize := do
  session.place_of_loop set party 0#usize

/-- [glaze::session::rising_below]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.rising_below_loop.body
  (set : Slice Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize set i
    let (iter2, b) ←
      if i1 < n
      then
        do
        let b1 : Bool ←
          if i = 0#usize
          then ok true
          else
            do
            let i2 ← i - 1#usize
            let i3 ← Slice.index_usize set i2
            let i4 ← Slice.index_usize set i
            ok (i3 < i4)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, ok1 && b))

/-- [glaze::session::rising_below]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.rising_below_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (n : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => session.rising_below_loop.body set n iter1 ok2)
    (iter, ok1)

/-- [glaze::session::rising_below]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.rising_below
  (set : Slice Std.Usize) (n : Std.Usize) : Result Bool := do
  let i := Slice.len set
  session.rising_below_loop { start := 0#usize, «end» := i } set n true

/-- [glaze::session::{glaze::session::Signer}::start]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.start
  (self : session.Signer) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← session.Reader.u16 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let t ← lift (UScalar.cast .Usize val1)
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      if t != g.row.signers
      then ok (core.result.Result.Err session.Abort.Malformed, self)
      else
        let (r5, r6) ← session.Reader.parties r4 t
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r7, r8) ← session.Reader.u16 r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let blocks ← lift (UScalar.cast .Usize val3)
            let r9 ← session.Reader.done r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s := alloc.vec.Vec.deref val2
              let g1 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
              let b ← session.rising_below s g1.row.n
              if b
              then
                let b1 ←
                  alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqUsize
                    val2 self.key.set
                if b1
                then
                  ok (core.result.Result.Err session.Abort.Coordinator, self)
                else
                  let b2 ← session.Signer.key_fits self
                  if b2
                  then
                    let g2 ←
                      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                        self.group
                    let i ← list.scale g2.row
                    if self.key.scale != i
                    then ok (core.result.Result.Err session.Abort.Key, self)
                    else
                      let s1 := alloc.vec.Vec.deref self.key.pairs
                      let s2 := alloc.vec.Vec.deref self.key.set
                      let b3 ← session.pairs_apart s1 s2 self.key.id
                      if b3
                      then
                        let s3 := alloc.vec.Vec.deref val2
                        let place ← session.place_of s3 self.key.id
                        if place = t
                        then
                          ok (core.result.Result.Err session.Abort.Coordinator,
                            self)
                        else
                          let g3 ←
                            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                              self.group
                          let i1 ← blocks * g3.per_block
                          let r10 ← session.Signer.coins_fit self val i1
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r10
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let (o, o1) := core.option.Option.take self.coins
                            match o with
                            | none =>
                              ok (core.result.Result.Err
                                session.Abort.Coordinator,
                                { self with coins := o1 })
                            | some held =>
                              let g4 ←
                                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref
                                  Global self.group
                              let r11 ←
                                session.Pool.new g4 self.key val val2 place
                                  blocks held.shares seed
                              let cf6 ←
                                core.result.Result.Insts.CoreOpsTry.branch r11
                              match cf6 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                let a ← tree.Tree.root val4.tree
                                let s4 ← lift (Array.to_slice a)
                                let out ←
                                  alloc.slice.Slice.to_vec core.clone.CloneU8
                                    s4
                                let s5 ← lift (Array.to_slice val4.toss_commit)
                                let out1 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 out s5
                                let s6 ←
                                  lift (Array.to_slice val4.check_commit)
                                let out2 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 out1 s6
                                ok (core.result.Result.Ok out2,
                                  {
                                    self
                                      with
                                      coins := o1,
                                      pool := (some val4),
                                      last_pool := (some val)
                                  })
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r12 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    (alloc.vec.Vec Std.U8)
                                    (core.convert.FromSame session.Abort)
                                    residual
                                ok (r12, { self with coins := o1 })
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r11 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                                session.Abort) residual
                            ok (r11, self)
                      else ok (core.result.Result.Err session.Abort.Key, self)
                  else ok (core.result.Result.Err session.Abort.Key, self)
              else ok (core.result.Result.Err session.Abort.Malformed, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r10 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
                  residual
              ok (r10, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
                residual
            ok (r9, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
              residual
          ok (r7, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
    ok (r3, self)

/-- [glaze::session::{glaze::session::Signer}::pool_start_on]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_start_on
  (self : session.Signer) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  session.Signer.start self msg seed

/-- [glaze::session::{glaze::session::Signer}::pool_start]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_start
  (self : session.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let s := alloc.vec.Vec.deref self.key.pairs
  let b ← session.own_apart s self.key.id
  if b
  then
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let b1 ← session.share_fits g.row self.key
    if b1
    then
      let seed ← session.hedged self.key session.step.START msg fresh
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) seed
      session.Signer.pool_start_on self msg a
    else ok (core.result.Result.Err session.Abort.Key, self)
  else ok (core.result.Result.Err session.Abort.Key, self)

/-- [glaze::session::thirds]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.thirds_loop.body
  (all : Slice (Array Std.U8 64#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← i1 + «at»
    let a ← Slice.index_usize all i2
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [glaze::session::thirds]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.thirds_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (Array Std.U8 64#usize))
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => session.thirds_loop.body all «at» iter1 out1)
    (iter, out)

/-- [glaze::session::thirds]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.thirds
  (all : Slice (Array Std.U8 64#usize)) («at» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) n
  session.thirds_loop { start := 0#usize, «end» := n } all «at» out

/-- [glaze::session::{glaze::session::Pool}::echo]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.echo
  (self : session.Pool) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let (l, b) ←
    match self.link with
    | session.Link.Started => ok (session.Link.Started, true)
    | session.Link.Echoed => ok (session.Link.Echoed, false)
    | session.Link.Tossed _ _ _ => ok (self.link, false)
    | session.Link.Opened _ _ _ => ok (self.link, false)
    | session.Link.Committed _ _ _ _ _ _ => ok (self.link, false)
    | session.Link.Settling _ _ _ _ => ok (self.link, false)
    | session.Link.Ready => ok (session.Link.Ready, false)
  if b
  then
    let t := alloc.vec.Vec.len self.set
    let r ← session.Reader.new msg
    let i ← 3#usize * t
    let (r1, r2) ← session.Reader.arrays 64#usize r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r3 ← session.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref val
        let roots ← session.thirds s 0#usize t
        let s1 := alloc.vec.Vec.deref val
        let commits ← session.thirds s1 1#usize t
        let s2 := alloc.vec.Vec.deref val
        let checks ← session.thirds s2 2#usize t
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) roots self.place
        let a1 ← tree.Tree.root self.tree
        let a2 ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a2
        if b1
        then
          ok (core.result.Result.Err session.Abort.Coordinator,
            { self with link := l })
        else
          let a3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 64#usize)) commits self.place
          let b2 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a3
              self.toss_commit
          if b2
          then
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l })
          else
            let a4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 64#usize)) checks self.place
            let b3 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a4
                self.check_commit
            if b3
            then
              ok (core.result.Result.Err session.Abort.Coordinator,
                { self with link := l })
            else
              let s3 ← lift (Array.to_slice self.toss_secret)
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
              ok (core.result.Result.Ok v,
                {
                  self
                    with
                    roots,
                    toss_commits := commits,
                    check_commits := checks,
                    link := session.Link.Echoed
                })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r4, { self with link := l })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r3, { self with link := l })
  else
    ok (core.result.Result.Err session.Abort.Coordinator,
      { self with link := l })

/-- [glaze::session::{glaze::session::Signer}::pool_echo]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_echo
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let (r, p1) ← session.Pool.echo p msg
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::first_miss]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.first_miss_loop.body
  (made : Slice (Array Std.U8 64#usize))
  (commits : Slice (Array Std.U8 64#usize)) (n : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if i < n
  then
    let a ← Slice.index_usize made i
    let a1 ← Slice.index_usize commits i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
    if b
    then let i1 ← i + 1#usize
         ok (cont i1)
    else ok (done i)
  else ok (done i)

/-- [glaze::session::first_miss]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.first_miss_loop
  (made : Slice (Array Std.U8 64#usize))
  (commits : Slice (Array Std.U8 64#usize)) (n : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => session.first_miss_loop.body made commits n i1)
    i

/-- [glaze::session::first_miss]:
    Source: 'glaze/core/src/session.rs' -/
@[reducible]
def _root_.glaze.session.first_miss
  (made : Slice (Array Std.U8 64#usize))
  (commits : Slice (Array Std.U8 64#usize)) (n : Std.Usize) :
  Result Std.Usize
  := do
  session.first_miss_loop made commits n 0#usize

/-- [glaze::session::{glaze::session::Pool}::secrets]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.secrets_loop.body
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.Usize) (label : Str)
  (secrets : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (made : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done made)
  | some i =>
    let s ← lift (Array.to_slice a)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← lift (UScalar.cast .U16 i1)
    let a1 ← lift (core.num.U16.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a1)
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) secrets i
    let s2 ← lift (Array.to_slice a2)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let a3 ← session.digest label s3
    let made1 ← alloc.vec.Vec.push made a3
    ok (cont (iter1, made1))

/-- [glaze::session::{glaze::session::Pool}::secrets]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.secrets_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.Usize) (label : Str)
  (secrets : alloc.vec.Vec (Array Std.U8 32#usize))
  (made : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, made1) => session.Pool.secrets_loop.body a v label secrets
      iter1 made1)
    (iter, made)

/-- [glaze::session::{glaze::session::Pool}::secrets]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.secrets
  (self : session.Pool) (msg : Slice Std.U8) (label : Str)
  (commits : Slice (Array Std.U8 64#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize))
    session.Abort)
  := do
  let t := alloc.vec.Vec.len self.set
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.arrays 32#usize r t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← session.Reader.done r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let made := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) t
      let made1 ←
        session.Pool.secrets_loop { start := 0#usize, «end» := t } self.id
          self.set label val made
      let s := alloc.vec.Vec.deref made1
      let miss ← session.first_miss s commits t
      if miss < t
      then let a ← session.Pool.blame self miss
           ok (core.result.Result.Err a)
      else ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U8 32#usize)) (core.convert.FromSame
        session.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U8 32#usize)) (core.convert.FromSame
      session.Abort) residual

/-- [glaze::session::{glaze::session::Pool}::toss_seed]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.toss_seed_loop.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize))
  (secrets : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← lift (UScalar.cast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 i
    let s1 ← lift (Array.to_slice a1)
    let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v2 i
    let s2 ← lift (Array.to_slice a2)
    let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
    let a3 ← Slice.index_usize secrets i
    let s3 ← lift (Array.to_slice a3)
    let x4 ← mldsa.keccak.Xof.absorb_string x3 s3
    ok (cont (iter1, x4))

/-- [glaze::session::{glaze::session::Pool}::toss_seed]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.toss_seed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize))
  (secrets : Slice (Array Std.U8 32#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => session.Pool.toss_seed_loop.body v v1 v2 secrets iter1
      x1)
    (iter, x)

/-- [glaze::session::{glaze::session::Pool}::toss_seed]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.toss_seed
  (self : session.Pool) (g : session.Group)
  (secrets : Slice (Array Std.U8 32#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 116#u8, 111#u8, 115#u8,
        115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice g.public.tr)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ←
    match g.name with
    | none => ok x1
    | some «name» =>
      do
      let s2 ← lift (Array.to_slice «name»)
      mldsa.keccak.Xof.absorb_string x1 s2
  let s2 ← lift (Array.to_slice self.id)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  let i := alloc.vec.Vec.len self.set
  let x4 ←
    session.Pool.toss_seed_loop { start := 0#usize, «end» := i } self.set
      self.roots self.toss_commits secrets x3
  mldsa.keccak.Xof.digest64 x4

/-- [glaze::session::{glaze::session::Pool}::toss]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.impl.toss_loop.body
  (sent : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) sent k
    let s ← lift (Array.to_slice a)
    let out1 ← session.put_fps out s
    ok (cont (iter1, out1))

/-- [glaze::session::{glaze::session::Pool}::toss]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.impl.toss_loop
  (iter : core.ops.range.Range Std.Usize)
  (sent : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Pool.impl.toss_loop.body sent iter1 out1)
    (iter, out)

/-- [glaze::session::{glaze::session::Pool}::toss]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.impl.toss
  (self : session.Pool) (g : session.Group) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let (l, b) ←
    match self.link with
    | session.Link.Started => ok (session.Link.Started, false)
    | session.Link.Echoed => ok (session.Link.Echoed, true)
    | session.Link.Tossed _ _ _ => ok (self.link, false)
    | session.Link.Opened _ _ _ => ok (self.link, false)
    | session.Link.Committed _ _ _ _ _ _ => ok (self.link, false)
    | session.Link.Settling _ _ _ _ => ok (self.link, false)
    | session.Link.Ready => ok (session.Link.Ready, false)
  if b
  then
    let s := alloc.vec.Vec.deref self.toss_commits
    let r ←
      session.Pool.secrets { self with link := l } msg (Rust.toStr
        "glaze/toss-commit") s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let seed ← session.Pool.toss_seed { self with link := l } g s1
      let lambda ← session.link_challenge seed
      let s2 := alloc.vec.Vec.deref self.coins
      let sent ← link.shares s2 lambda
      let i := alloc.vec.Vec.len sent
      let i1 ← i * 4#usize
      let i2 ← i1 * session.FP_BYTES
      let out := alloc.vec.Vec.with_capacity Std.U8 i2
      let i3 := alloc.vec.Vec.len sent
      let out1 ←
        session.Pool.impl.toss_loop { start := 0#usize, «end» := i3 } sent out
      ok (core.result.Result.Ok out1,
        { self with link := (session.Link.Tossed seed lambda sent) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r1, { self with link := l })
  else
    ok (core.result.Result.Err session.Abort.Coordinator,
      { self with link := l })

/-- [glaze::session::{glaze::session::Signer}::pool_toss]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_toss
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.impl.toss p g msg
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::fours]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.fours_loop.body
  (all : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 4#usize * i
    let f ← Slice.index_usize all i1
    let i2 ← 4#usize * i
    let i3 ← i2 + 1#usize
    let f1 ← Slice.index_usize all i3
    let i4 ← 4#usize * i
    let i5 ← i4 + 2#usize
    let f2 ← Slice.index_usize all i5
    let i6 ← 4#usize * i
    let i7 ← i6 + 3#usize
    let f3 ← Slice.index_usize all i7
    let out1 ←
      alloc.vec.Vec.push out (Array.make 4#usize [ f, f1, f2, f3 ] : Array
        glaze_proof.field.Fp 4#usize)
    ok (cont (iter1, out1))

/-- [glaze::session::fours]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.fours_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice glaze_proof.field.Fp)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, out1) => session.fours_loop.body all iter1 out1)
    (iter, out)

/-- [glaze::session::fours]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.fours
  (all : Slice glaze_proof.field.Fp) (n : Std.Usize) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) n
  session.fours_loop { start := 0#usize, «end» := n } all out

/-- [glaze::session::{glaze::session::Pool}::open_links]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.open_links
  (self : session.Pool) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  match self.link with
  | session.Link.Started =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Echoed =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Tossed seed lambda sent =>
    let count := alloc.vec.Vec.len sent
    let r ← session.Reader.new msg
    let i ← 4#usize * count
    let (r1, r2) ← session.Reader.fps r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r3 ← session.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref val
        let v ← session.fours s count
        let s1 ← lift (Array.to_slice self.check_secret)
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        ok (core.result.Result.Ok v1,
          { self with link := (session.Link.Opened seed lambda v) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r4, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r3, self)
  | session.Link.Opened _ _ _ =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Committed _ _ _ _ _ _ =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Settling _ _ _ _ =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Ready =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)

/-- [glaze::session::{glaze::session::Signer}::pool_link]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_link
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let (r, p1) ← session.Pool.open_links p msg
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::check_commit]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.check_commit
  (pool : Array Std.U8 32#usize) (party : Std.Usize)
  (share : Array glaze_proof.field.Fp 3#usize) (salt : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← 3#usize * session.FP_BYTES
  let b := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice share)
  let b1 ← session.put_fps b s
  let s1 ← lift (Array.to_slice pool)
  let i1 ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a)
  let s3 := alloc.vec.Vec.deref b1
  let s4 ← lift (Array.to_slice salt)
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
  session.digest (Rust.toStr "glaze/check-commit") s5

/-- [glaze::session::{glaze::session::Pool}::check_seed]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.check_seed_loop.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (secrets : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← lift (UScalar.cast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 i
    let s1 ← lift (Array.to_slice a1)
    let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
    let a2 ← Slice.index_usize secrets i
    let s2 ← lift (Array.to_slice a2)
    let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
    ok (cont (iter1, x3))

/-- [glaze::session::{glaze::session::Pool}::check_seed]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.check_seed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (secrets : Slice (Array Std.U8 32#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => session.Pool.check_seed_loop.body v v1 secrets iter1
      x1)
    (iter, x)

/-- [glaze::session::{glaze::session::Pool}::check_seed]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.check_seed
  (self : session.Pool) (toss : Array Std.U8 64#usize)
  (secrets : Slice (Array Std.U8 32#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 99#u8, 104#u8, 101#u8,
        99#u8, 107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice self.id)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← lift (Array.to_slice toss)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let i := alloc.vec.Vec.len self.set
  let x3 ←
    session.Pool.check_seed_loop { start := 0#usize, «end» := i } self.set
      self.check_commits secrets x2
  mldsa.keccak.Xof.digest64 x3

/-- [glaze::session::{glaze::session::Pool}::check]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.check
  (self : session.Pool) (key1 : session.Key) (msg : Slice Std.U8)
  (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let (l, b) ←
    match self.link with
    | session.Link.Started => ok (session.Link.Started, false)
    | session.Link.Echoed => ok (session.Link.Echoed, false)
    | session.Link.Tossed _ _ _ => ok (self.link, false)
    | session.Link.Opened _ _ _ => ok (self.link, true)
    | session.Link.Committed _ _ _ _ _ _ => ok (self.link, false)
    | session.Link.Settling _ _ _ _ => ok (self.link, false)
    | session.Link.Ready => ok (session.Link.Ready, false)
  if b
  then
    let s := alloc.vec.Vec.deref self.check_commits
    let r ←
      session.Pool.secrets { self with link := l } msg (Rust.toStr
        "glaze/check-toss-commit") s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (l1, l2) := core.mem.replace l session.Link.Ready
      match l1 with
      | session.Link.Started =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Echoed =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Tossed _ _ _ =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Opened seed1 lambda links =>
        let s1 := alloc.vec.Vec.deref val
        let check_seed ←
          session.Pool.check_seed { self with link := l2 } seed1 s1
        let i := alloc.vec.Vec.len links
        let rho ← link.coefficients check_seed i
        let s2 := alloc.vec.Vec.deref links
        let view ← link.view seed1 check_seed s2
        let s3 := alloc.vec.Vec.deref self.coins
        let s4 := alloc.vec.Vec.deref links
        let s5 := alloc.vec.Vec.deref rho
        let a ← link.check_share s3 lambda s4 s5
        let s6 := alloc.vec.Vec.deref key1.pairs
        let s7 := alloc.vec.Vec.deref self.set
        let a1 ← link.check_pad s6 key1.id s7 self.id view
        let share ← link.add a a1
        let s8 ← lift (Array.to_slice seed)
        let s9 ← lift (Array.to_slice self.id)
        let i1 ← lift (UScalar.cast .U16 key1.id)
        let a2 ← lift (core.num.U16.to_le_bytes i1)
        let s10 ← lift (Array.to_slice a2)
        let s11 ← lift (Array.to_slice (Array.make 3#usize [ s8, s9, s10 ]))
        let d ← draw.Draw.new (Rust.toStr "glaze/check-salt") s11
        let (salt, _) ← draw.Draw.key d
        let a3 ← session.check_commit self.id key1.id share salt
        let commit ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a3
        let s12 ← lift (Array.to_slice commit)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s12
        ok (core.result.Result.Ok v,
          {
            self
              with
              link :=
                (session.Link.Committed seed1 lambda links share salt commit)
          })
      | session.Link.Committed _ _ _ _ _ _ =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Settling _ _ _ _ =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Ready =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r1, { self with link := l })
  else
    ok (core.result.Result.Err session.Abort.Coordinator,
      { self with link := l })

/-- [glaze::session::{glaze::session::Signer}::pool_check_on]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_check_on
  (self : session.Signer) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let (r, p1) ← session.Pool.check p self.key msg seed
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::{glaze::session::Signer}::pool_check]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_check
  (self : session.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let seed ← session.hedged self.key session.step.CHECK msg fresh
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  session.Signer.pool_check_on self msg a

/-- [glaze::session::{glaze::session::Pool}::settle]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.settle
  (self : session.Pool) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  match self.link with
  | session.Link.Started =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Echoed =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Tossed _ _ _ =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Opened _ _ _ =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Committed _ _ _ _ _ commit =>
    let r ← session.Reader.new msg
    let i := alloc.vec.Vec.len self.set
    let (r1, r2) ← session.Reader.arrays 64#usize r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r3 ← session.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) val self.place
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a commit
        if b
        then ok (core.result.Result.Err session.Abort.Coordinator, self)
        else
          let (l, l1) := core.mem.replace self.link session.Link.Ready
          match l with
          | session.Link.Started =>
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l1 })
          | session.Link.Echoed =>
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l1 })
          | session.Link.Tossed _ _ _ =>
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l1 })
          | session.Link.Opened _ _ _ =>
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l1 })
          | session.Link.Committed seed lambda links share salt _ =>
            let i1 ← 3#usize * session.FP_BYTES
            let i2 ← i1 + 32#usize
            let out := alloc.vec.Vec.with_capacity Std.U8 i2
            let s ← lift (Array.to_slice share)
            let out1 ← session.put_fps out s
            let s1 ← lift (Array.to_slice salt)
            let out2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
            ok (core.result.Result.Ok out2,
              { self with link := (session.Link.Settling seed lambda links val)
              })
          | session.Link.Settling _ _ _ _ =>
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l1 })
          | session.Link.Ready =>
            ok (core.result.Result.Err session.Abort.Coordinator,
              { self with link := l1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r4, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r3, self)
  | session.Link.Settling _ _ _ _ =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)
  | session.Link.Ready =>
    ok (core.result.Result.Err session.Abort.Coordinator, self)

/-- [glaze::session::{glaze::session::Signer}::pool_settle]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_settle
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let (r, p1) ← session.Pool.settle p msg
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::read_opening]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.read_opening
  (b : Array Std.U8 50#usize) :
  Result (core.result.Result ((Array glaze_proof.field.Fp 3#usize) × (Array
    Std.U8 32#usize)) session.Abort)
  := do
  let s ← lift (Array.to_slice b)
  let r ← session.Reader.new s
  let (r1, r2) ← session.Reader.fps r 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, _) ← session.Reader.array 32#usize r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 0#usize
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 1#usize
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 2#usize
      ok (core.result.Result.Ok (Array.make 3#usize [ f, f1, f2 ], val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array glaze_proof.field.Fp 3#usize) × (Array Std.U8 32#usize))
        (core.convert.FromSame session.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array glaze_proof.field.Fp 3#usize) × (Array Std.U8 32#usize))
      (core.convert.FromSame session.Abort) residual

/-- [glaze::session::{glaze::session::Pool}::opened_sum]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.opened_sum_loop.body
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 50#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array glaze_proof.field.Fp 3#usize)
  (made : alloc.vec.Vec (Array Std.U8 64#usize)) (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize) × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    Bool) ((Array glaze_proof.field.Fp 3#usize) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, made, below))
  | some i =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        50#usize)) all i
    let r ← session.read_opening a1
    match r with
    | core.result.Result.Ok p =>
      let (share, salt) := p
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let a2 ← session.check_commit a i1 share salt
      let made1 ← alloc.vec.Vec.push made a2
      let sum1 ← link.add sum share
      ok (cont (iter1, sum1, made1, below))
    | core.result.Result.Err _ => ok (cont (iter1, sum, made, false))

/-- [glaze::session::{glaze::session::Pool}::opened_sum]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.opened_sum_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec (Array Std.U8 50#usize))
  (sum : Array glaze_proof.field.Fp 3#usize)
  (made : alloc.vec.Vec (Array Std.U8 64#usize)) (below : Bool) :
  Result ((Array glaze_proof.field.Fp 3#usize) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × Bool)
  := do
  loop
    (fun (iter1, sum1, made1, below1) => session.Pool.opened_sum_loop.body a v
      all iter1 sum1 made1 below1)
    (iter, sum, made, below)

/-- [glaze::session::{glaze::session::Pool}::opened_sum]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.opened_sum
  (self : session.Pool) (msg : Slice Std.U8)
  (commits : Slice (Array Std.U8 64#usize)) :
  Result (core.result.Result (Array glaze_proof.field.Fp 3#usize)
    session.Abort)
  := do
  let t := alloc.vec.Vec.len self.set
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.arrays 50#usize r t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← session.Reader.done r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let f ← glaze_proof.field.Fp.new 0#u64
      let sum := Array.repeat 3#usize f
      let made := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) t
      let (sum1, made1, below) ←
        session.Pool.opened_sum_loop { start := 0#usize, «end» := t } 
          self.id self.set val sum made true
      if below
      then
        let s := alloc.vec.Vec.deref made1
        let miss ← session.first_miss s commits t
        if miss < t
        then let a ← session.Pool.blame self miss
             ok (core.result.Result.Err a)
        else ok (core.result.Result.Ok sum1)
      else ok (core.result.Result.Err session.Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array glaze_proof.field.Fp 3#usize) (core.convert.FromSame
        session.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array glaze_proof.field.Fp 3#usize) (core.convert.FromSame
      session.Abort) residual

/-- [glaze::session::{glaze::session::Pool}::ready]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.ready
  (self : session.Pool) (msg : Slice Std.U8) :
  Result ((core.result.Result Bool session.Abort) × session.Pool)
  := do
  let (l, sum) ←
    match self.link with
    | session.Link.Started =>
      ok (session.Link.Started, core.result.Result.Err
        session.Abort.Coordinator)
    | session.Link.Echoed =>
      ok (session.Link.Echoed, core.result.Result.Err
        session.Abort.Coordinator)
    | session.Link.Tossed _ _ _ =>
      ok (self.link, core.result.Result.Err session.Abort.Coordinator)
    | session.Link.Opened _ _ _ =>
      ok (self.link, core.result.Result.Err session.Abort.Coordinator)
    | session.Link.Committed _ _ _ _ _ _ =>
      ok (self.link, core.result.Result.Err session.Abort.Coordinator)
    | session.Link.Settling _ _ _ commits =>
      do
      let s := alloc.vec.Vec.deref commits
      let sum1 ← session.Pool.opened_sum self msg s
      ok (self.link, sum1)
    | session.Link.Ready =>
      ok (session.Link.Ready, core.result.Result.Err session.Abort.Coordinator)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch sum
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f ← glaze_proof.field.Fp.new 0#u64
    let a := Array.repeat 3#usize f
    let b ←
      core.array.equality.PartialEqArray.ne
        glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp val a
    if b
    then ok (core.result.Result.Ok false, { self with link := l })
    else
      let (l1, l2) := core.mem.replace l session.Link.Ready
      match l1 with
      | session.Link.Started =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Echoed =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Tossed _ _ _ =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Opened _ _ _ =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Committed _ _ _ _ _ _ =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
      | session.Link.Settling seed lambda links _ =>
        ok (core.result.Result.Ok true,
          { self with link := l2, toss := (some { seed, lambda, links }) })
      | session.Link.Ready =>
        ok (core.result.Result.Err session.Abort.Coordinator,
          { self with link := l2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame session.Abort) residual
    ok (r, { self with link := l })

/-- [glaze::session::{glaze::session::Signer}::pool_ready]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.pool_ready
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result Unit session.Abort) × session.Signer)
  := do
  let (zero, o) ←
    match self.pool with
    | none => ok (core.result.Result.Err session.Abort.Coordinator, none)
    | some p =>
      do
      let (zero1, p1) ← session.Pool.ready p msg
      ok (zero1, some p1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch zero
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then ok (core.result.Result.Ok (), { self with pool := o })
    else
      ok (core.result.Result.Err session.Abort.Nobody,
        { self with pool := none })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame session.Abort) residual
    ok (r, { self with pool := o })

/-- [glaze::session::OPENING]
    Source: 'glaze/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.glaze.session.OPENING : Result Std.Usize := do
  let i ← 3#usize * session.FP_BYTES
  i + 32#usize

/-- [glaze::session::pad_commit]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.pad_commit
  (pool : Array Std.U8 32#usize) (party : Std.Usize) (block : Std.Usize)
  (seed : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice pool)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let i1 ← lift (UScalar.cast .U16 block)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  session.digest (Rust.toStr "glaze/pad-commit") s4

/-- [glaze::session::content_of]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.content_of_loop0.body
  (iter : core.slice.iter.Iter Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.slice.iter.Iter Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done x)
  | some s =>
    let i ← lift (UScalar.cast .U16 s)
    let a ← lift (core.num.U16.to_le_bytes i)
    let s1 ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb_string x s1
    ok (cont (iter1, x1))

/-- [glaze::session::content_of]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.content_of_loop0
  (iter : core.slice.iter.Iter Std.Usize) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => session.content_of_loop0.body iter1 x1)
    (iter, x)

/-- [glaze::session::content_of]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.content_of_loop1.body
  (iter : core.slice.iter.Iter (Array Std.U8 64#usize)) (x : mldsa.keccak.Xof)
  :
  Result (ControlFlow ((core.slice.iter.Iter (Array Std.U8 64#usize)) ×
    mldsa.keccak.Xof) mldsa.keccak.Xof)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done x)
  | some c =>
    let s ← lift (Array.to_slice c)
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    ok (cont (iter1, x1))

/-- [glaze::session::content_of]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.content_of_loop1
  (iter : core.slice.iter.Iter (Array Std.U8 64#usize)) (x : mldsa.keccak.Xof)
  :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => session.content_of_loop1.body iter1 x1)
    (iter, x)

/-- [glaze::session::content_of]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.content_of
  (pool : Array Std.U8 32#usize) (toss : Array Std.U8 64#usize)
  (block : Std.Usize) (set : Slice Std.Usize) (mu : Array Std.U8 64#usize)
  (cms : Slice (Array Std.U8 64#usize)) (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 99#u8, 111#u8, 110#u8,
        116#u8, 101#u8, 110#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice pool)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← lift (Array.to_slice toss)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let i ← lift (UScalar.cast .U16 block)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter set
  let x4 ← session.content_of_loop0 iter x3
  let s4 ← lift (Array.to_slice mu)
  let x5 ← mldsa.keccak.Xof.absorb_string x4 s4
  let iter1 ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter cms
  let x6 ← session.content_of_loop1 iter1 x5
  let x7 ← mldsa.keccak.Xof.absorb_string x6 sums
  mldsa.keccak.Xof.digest64 x7

/-- [glaze::session::open_sums]: loop body 2:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.open_sums_loop0_loop0_loop0.body
  (pad : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (pad_sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad_sum)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) pad x
    let i1 ← lift (UScalar.cast .U32 i)
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        pad_sum x
    let i3 ← i2 + i1
    let pad_sum1 := index_mut_back i3
    ok (cont (iter1, pad_sum1))

/-- [glaze::session::open_sums]: loop 2:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.open_sums_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (pad_sum : alloc.vec.Vec Std.U32)
  (pad : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad_sum1) => session.open_sums_loop0_loop0_loop0.body pad
      iter1 pad_sum1)
    (iter, pad_sum)

/-- [glaze::session::open_sums]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.open_sums_loop0_loop0.body
  (g : session.Group) (pool : Array Std.U8 32#usize) (set : Slice Std.Usize)
  (block : Std.Usize) (pads : Slice (Array Std.U8 32#usize))
  (k_rows : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pad_sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad_sum)
  | some l =>
    let i ← Slice.index_usize set l
    let a ← Slice.index_usize pads l
    let pad ← session.cell_pad pool i block a k k_rows g.row.cell_bits
    let i1 ← k_rows * 256#usize
    let pad_sum1 ←
      session.open_sums_loop0_loop0_loop0 { start := 0#usize, «end» := i1 }
        pad_sum pad
    ok (cont (iter1, pad_sum1))

/-- [glaze::session::open_sums]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.open_sums_loop0_loop0
  (g : session.Group) (iter : core.ops.range.Range Std.Usize)
  (pool : Array Std.U8 32#usize) (set : Slice Std.Usize) (block : Std.Usize)
  (pads : Slice (Array Std.U8 32#usize)) (k_rows : Std.Usize) (k : Std.Usize)
  (pad_sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad_sum1) => session.open_sums_loop0_loop0.body g pool set
      block pads k_rows k iter1 pad_sum1)
    (iter, pad_sum)

/-- [glaze::session::open_sums]: loop body 4:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.open_sums_loop0_loop1_loop0.body
  (k_rows : Std.Usize) (cells_mod : Std.U32) (vals : alloc.vec.Vec Std.U64)
  (k : Std.Usize) (pad_sum : alloc.vec.Vec Std.U32) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some i =>
    let i1 ← r * 256#usize
    let x ← i1 + i
    let i2 ← k * k_rows
    let i3 ← i2 * 256#usize
    let i4 ← i3 + x
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) vals
        i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 + cells_mod
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        pad_sum x
    let i9 ← i8 % cells_mod
    let i10 ← i7 - i9
    let i11 ← i10 % cells_mod
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) cells r
    let i12 ← lift (UScalar.cast .U16 i11)
    let a1 ← Array.update a i i12
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze::session::open_sums]: loop 4:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.open_sums_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (k_rows : Std.Usize)
  (cells_mod : Std.U32) (vals : alloc.vec.Vec Std.U64) (k : Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize))
  (pad_sum : alloc.vec.Vec Std.U32) (r : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, cells1) => session.open_sums_loop0_loop1_loop0.body k_rows
      cells_mod vals k pad_sum r iter1 cells1)
    (iter, cells)

/-- [glaze::session::open_sums]: loop body 3:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.open_sums_loop0_loop1.body
  (k_rows : Std.Usize) (cells_mod : Std.U32) (vals : alloc.vec.Vec Std.U64)
  (k : Std.Usize) (pad_sum : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some r =>
    let cells1 ←
      session.open_sums_loop0_loop1_loop0
        { start := 0#usize, «end» := 256#usize } k_rows cells_mod vals k cells
        pad_sum r
    ok (cont (iter1, cells1))

/-- [glaze::session::open_sums]: loop 3:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.open_sums_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (k_rows : Std.Usize)
  (cells_mod : Std.U32) (vals : alloc.vec.Vec Std.U64) (k : Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize))
  (pad_sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, cells1) => session.open_sums_loop0_loop1.body k_rows cells_mod
      vals k pad_sum iter1 cells1)
    (iter, cells)

/-- [glaze::session::open_sums]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.open_sums_loop0.body
  (g : session.Group) (pool : Array Std.U8 32#usize) (set : Slice Std.Usize)
  (block : Std.Usize) (pads : Slice (Array Std.U8 32#usize))
  (k_rows : Std.Usize) (cells_mod : Std.U32) (vals : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Array Std.U16 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U16 256#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a := Array.repeat 256#usize 0#u16
    let cells ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16)
        a k_rows
    let i ← k_rows * 256#usize
    let pad_sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let i1 := Slice.len pads
    let pad_sum1 ←
      session.open_sums_loop0_loop0 g { start := 0#usize, «end» := i1 } pool
        set block pads k_rows k pad_sum
    let cells1 ←
      session.open_sums_loop0_loop1 { start := 0#usize, «end» := k_rows }
        k_rows cells_mod vals k cells pad_sum1
    let out1 ← alloc.vec.Vec.push out cells1
    ok (cont (iter1, out1))

/-- [glaze::session::open_sums]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.open_sums_loop0
  (g : session.Group) (iter : core.ops.range.Range Std.Usize)
  (pool : Array Std.U8 32#usize) (set : Slice Std.Usize) (block : Std.Usize)
  (pads : Slice (Array Std.U8 32#usize)) (k_rows : Std.Usize)
  (cells_mod : Std.U32) (vals : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec (alloc.vec.Vec (Array Std.U16 256#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, out1) => session.open_sums_loop0.body g pool set block pads
      k_rows cells_mod vals iter1 out1)
    (iter, out)

/-- [glaze::session::open_sums]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.open_sums
  (g : session.Group) (pool : Array Std.U8 32#usize) (set : Slice Std.Usize)
  (block : Std.Usize) (sums : Slice Std.U8)
  (pads : Slice (Array Std.U8 32#usize)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec (Array Std.U16 256#usize))))
  := do
  let k_rows ← params.Format.k g.row.format
  let cells_mod ← 1#u32 <<< g.row.cell_bits
  let i ← g.per_block * k_rows
  let i1 ← i * 256#usize
  let o ← session.unpack_bits sums g.row.cell_bits i1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len pads
    let i3 := Slice.len set
    if i2 != i3
    then ok none
    else
      let out :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U16 256#usize))
          g.per_block
      let out1 ←
        session.open_sums_loop0 g { start := 0#usize, «end» := g.per_block }
          pool set block pads k_rows cells_mod val out
      ok (some out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec (Array Std.U16 256#usize))) residual

/-- [glaze::session::add_cells]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.add_cells_loop.body
  (bits : Std.U32) (v : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (acc : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some x =>
    let i ← Slice.index_usize acc x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v x
    let i2 ← i + i1
    let i3 ← 1#u64 <<< bits
    let i4 ← i2 % i3
    let s ← Slice.update acc x i4
    ok (cont (iter1, s))

/-- [glaze::session::add_cells]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.add_cells_loop
  (iter : core.ops.range.Range Std.Usize) (acc : Slice Std.U64)
  (bits : Std.U32) (v : alloc.vec.Vec Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, acc1) => session.add_cells_loop.body bits v iter1 acc1)
    (iter, acc)

/-- [glaze::session::add_cells]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_cells
  (acc : Slice Std.U64) (reply : Slice Std.U8) (bits : Std.U32) :
  Result (Bool × (Slice Std.U64))
  := do
  let i := Slice.len acc
  let o ← session.unpack_bits reply bits i
  match o with
  | none => ok (false, acc)
  | some v =>
    let i1 := Slice.len acc
    let acc1 ←
      session.add_cells_loop { start := 0#usize, «end» := i1 } acc bits v
    ok (true, acc1)

/-- [glaze::session::add_all_cells]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_all_cells
  (acc : Slice Std.U64) (padded : Slice (Slice Std.U8)) («from» : Std.Usize)
  (bits : Std.U32) :
  Result (Bool × (Slice Std.U64))
  := do
  let i := Slice.len padded
  if «from» >= i
  then ok (true, acc)
  else
    let s ← Slice.index_usize padded «from»
    let _ ← Slice.index_usize padded «from»
    let (b, acc1) ← session.add_cells acc s bits
    if b
    then let i1 ← «from» + 1#usize
         session.add_all_cells acc1 padded i1 bits
    else ok (false, acc1)
partial_fixpoint

/-- [glaze::session::sum_cells]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.sum_cells
  (g : session.Group) (padded : Slice (Slice Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← params.Format.k g.row.format
  let i1 ← g.per_block * i
  let count ← i1 * 256#usize
  let acc ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc)
  let (b, s1) ← session.add_all_cells s padded 0#usize g.row.cell_bits
  if b
  then
    let i2 ← lift (UScalar.cast .Usize g.row.cell_bits)
    let i3 ← count * i2
    let i4 ← i3 / 8#usize
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let acc1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref acc1
    let out1 ← session.pack_bits s2 g.row.cell_bits out
    ok (some out1)
  else ok none

/-- [glaze::session::add_links]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.add_links_loop.body
  (r : session.Reader) (v : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) ((Slice glaze_proof.field.Fp) × (Slice Std.U8) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, r.b, r.at))
  | some x =>
    let (f, index_mut_back) ← Slice.index_mut_usize sum x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v x
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let s := index_mut_back f2
    ok (cont (iter1, s))

/-- [glaze::session::add_links]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.add_links_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice glaze_proof.field.Fp)
  (r : session.Reader) (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result ((Slice glaze_proof.field.Fp) × (Slice Std.U8) × Std.Usize)
  := do
  loop
    (fun (iter1, sum1) => session.add_links_loop.body r v iter1 sum1)
    (iter, sum)

/-- [glaze::session::add_links]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_links
  (sum : Slice glaze_proof.field.Fp) (reply : Slice Std.U8) :
  Result (Bool × (Slice glaze_proof.field.Fp))
  := do
  let r ← session.Reader.new reply
  let i := Slice.len sum
  let (r1, r2) ← session.Reader.fps r i
  match r1 with
  | core.result.Result.Ok v =>
    let i1 := Slice.len sum
    let (sum1, s, i2) ←
      session.add_links_loop { start := 0#usize, «end» := i1 } sum r2 v
    let r3 ← session.Reader.done { b := s, «at» := i2 }
    let b ← core.result.Result.is_ok r3
    ok (b, sum1)
  | core.result.Result.Err _ => ok (false, sum)

/-- [glaze::session::add_all_links]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_all_links
  (sum : Slice glaze_proof.field.Fp) (shares : Slice (Slice Std.U8))
  («from» : Std.Usize) :
  Result (Bool × (Slice glaze_proof.field.Fp))
  := do
  let i := Slice.len shares
  if «from» >= i
  then ok (true, sum)
  else
    let s ← Slice.index_usize shares «from»
    let _ ← Slice.index_usize shares «from»
    let (b, sum1) ← session.add_links sum s
    if b
    then let i1 ← «from» + 1#usize
         session.add_all_links sum1 shares i1
    else ok (false, sum1)
partial_fixpoint

/-- [glaze::session::sum_links]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.sum_links
  (count : Std.Usize) (shares : Slice (Slice Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let f ← glaze_proof.field.Fp.new 0#u64
  let i ← 4#usize * count
  let sum ← alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone f i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
  let (b, s1) ← session.add_all_links s shares 0#usize
  if b
  then
    let i1 ← 4#usize * count
    let i2 ← i1 * session.FP_BYTES
    let out := alloc.vec.Vec.with_capacity Std.U8 i2
    let sum1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref sum1
    let out1 ← session.put_fps out s2
    ok (some out1)
  else ok none

/-- [glaze::session::in_window]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.in_window_loop.body
  (scores : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let f ← Slice.index_usize scores i
    let v1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign v f
    ok (cont (iter1, v1))

/-- [glaze::session::in_window]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.in_window_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice glaze_proof.field.Fp)
  (v : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, v1) => session.in_window_loop.body scores iter1 v1)
    (iter, v)

/-- [glaze::session::in_window]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.in_window
  (g : session.Group) (scores : Slice glaze_proof.field.Fp) : Result Bool := do
  let v ← glaze_proof.field.Fp.new 0#u64
  let i := Slice.len scores
  let v1 ← session.in_window_loop { start := 0#usize, «end» := i } scores v
  let i1 ← glaze_proof.field.Fp.to_u64 v1
  let x ← lift (UScalar.hcast .I64 i1)
  if x >= g.derived.level
  then let i2 ← g.derived.level + g.derived.window
       ok (x < i2)
  else ok false

/-- [glaze::session::add_response]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.add_response_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.U32) (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Bool) (Bool × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, z))
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v x
    let i1 ← lift (IScalar.hcast .U64 params.Q)
    let i2 ← Slice.index_usize z x
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v x
    let i4 ← mldsa.ring.reduce i3
    let i5 ← mldsa.ring.add i2 i4
    let s ← Slice.update z x i5
    ok (cont (iter1, s, below && (i < i1)))

/-- [glaze::session::add_response]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.add_response_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32)
  (v : alloc.vec.Vec Std.U64) (below : Bool) :
  Result (Bool × (Slice Std.U32))
  := do
  loop
    (fun (iter1, z1, below1) => session.add_response_loop.body v iter1 z1
      below1)
    (iter, z, below)

/-- [glaze::session::add_response]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_response
  (z : Slice Std.U32) (response : Slice Std.U8) :
  Result (Bool × (Slice Std.U32))
  := do
  let i := Slice.len z
  let o ← session.unpack_bits response 23#u32 i
  match o with
  | none => ok (false, z)
  | some v =>
    let i1 := Slice.len z
    session.add_response_loop { start := 0#usize, «end» := i1 } z v true

/-- [glaze::session::add_all_responses]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_all_responses
  (z : Slice Std.U32) (responses : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result (Bool × (Slice Std.U32))
  := do
  let i := Slice.len responses
  if «from» >= i
  then ok (true, z)
  else
    let s ← Slice.index_usize responses «from»
    let _ ← Slice.index_usize responses «from»
    let (b, z1) ← session.add_response z s
    if b
    then let i1 ← «from» + 1#usize
         session.add_all_responses z1 responses i1
    else ok (false, z1)
partial_fixpoint

/-- [glaze::session::centre_times]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.centre_times
  (g : session.Group) (c : Array Std.I64 256#usize) (j : Std.Usize) :
  Result (Array Std.I64 256#usize)
  := do
  match g.centre with
  | none => ok (Array.repeat 256#usize 0#i64)
  | some u0 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) u0 j
    ring.mul_sparse c a

/-- [glaze::session::centred_sum]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.centred_sum_loop.body
  (u : Array Std.I64 256#usize) (sum : Slice Std.U32)
  (cu : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← Slice.index_usize sum i
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i1 + i3
    let i5 ← Array.index_usize cu i
    let i6 ← i4 - i5
    let i7 ← mldsa.ring.reduce_signed i6
    let i8 ← mldsa.ring.centre i7
    let i9 ← lift (IScalar.cast .I64 i8)
    let a ← Array.update z i i9
    ok (cont (iter1, a))

/-- [glaze::session::centred_sum]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.centred_sum_loop
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I64 256#usize)
  (sum : Slice Std.U32) (cu : Array Std.I64 256#usize)
  (z : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, z1) => session.centred_sum_loop.body u sum cu iter1 z1)
    (iter, z)

/-- [glaze::session::centred_sum]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.centred_sum
  (u : Array Std.I64 256#usize) (sum : Slice Std.U32)
  (cu : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  let z := Array.repeat 256#usize 0#i64
  session.centred_sum_loop { start := 0#usize, «end» := ring.N } u sum cu z

/-- [glaze::session::summed]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.summed_loop.body
  (f : params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32) (i9 : Std.Usize)
  (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64) (d : params.Derived)
  (p : fips.Public) (t : steer.Table) (s : nonce.Samplers)
  (p1 : glaze_proof.params.Params) (i13 : Std.Usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o1 : Option (Array Std.U8 65#usize)) (pick : steer.Pick)
  (sum : Slice Std.U32) (u : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done z)
  | some j =>
    let cu ←
      session.centre_times
        {
          row :=
            {
              format := f,
              t := i,
              n := i1,
              signers := i2,
              widths := a,
              dev1 := i3,
              dev2 := i4,
              b := i5,
              level := i6,
              chain := i7,
              cell_bits := i8,
              per_block := i9,
              number := i10,
              dev0 := i11,
              bar := i12
            },
          derived := d,
          «public» := p,
          steering := t,
          samplers := s,
          proof := p1,
          per_block := i13,
          centre := o,
          «name» := o1
        } pick.c j
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) u j
    let i14 ← j * 256#usize
    let i15 ← j + 1#usize
    let i16 ← i15 * 256#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) sum { start := i14, «end» := i16 }
    let a2 ← session.centred_sum a1 s1 cu
    let z1 ← alloc.vec.Vec.push z a2
    ok (cont (iter1, z1))

/-- [glaze::session::summed]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.summed_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Format) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.I64 2#usize) (i3 : Std.I64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : Std.Usize) (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64)
  (d : params.Derived) (p : fips.Public) (t : steer.Table) (s : nonce.Samplers)
  (p1 : glaze_proof.params.Params) (i13 : Std.Usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o1 : Option (Array Std.U8 65#usize)) (pick : steer.Pick)
  (sum : Slice Std.U32) (u : alloc.vec.Vec (Array Std.I64 256#usize))
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, z1) => session.summed_loop.body f i i1 i2 a i3 i4 i5 i6 i7 i8
      i9 i10 i11 i12 d p t s p1 i13 o o1 pick sum u iter1 z1)
    (iter, z)

/-- [glaze::session::summed]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.summed
  (g : session.Group) (pick : steer.Pick) (sum : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let u ← steer.offset g.row.format pick
  let i := alloc.vec.Vec.len u
  let z := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) i
  let i1 := alloc.vec.Vec.len u
  session.summed_loop { start := 0#usize, «end» := i1 } g.row.format 
    g.row.t g.row.n g.row.signers g.row.widths g.row.dev1 g.row.dev2 
    g.row.b g.row.level g.row.chain g.row.cell_bits g.row.per_block
    g.row.number g.row.dev0 g.row.bar g.derived g.public g.steering g.samplers
    g.proof g.per_block g.centre g.name pick sum u z

/-- [glaze::session::combine]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.combine
  (g : session.Group) (pick : steer.Pick) (responses : Slice (Slice Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let l ← params.Format.l g.row.format
  let i ← l * 256#usize
  let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
  let (b, s1) ← session.add_all_responses s responses 0#usize
  if b
  then
    let sum1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref sum1
    let z ← session.summed g pick s2
    let s3 ← lift (Array.to_slice pick.c_tilde)
    let s4 := alloc.vec.Vec.deref z
    let s5 := alloc.vec.Vec.deref pick.w1
    fips.Public.finish g.public s3 s4 s5
  else ok none

/-- [glaze::session::draw_attempt]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.draw_attempt
  (g : session.Group) (key1 : session.Key) (toss : Array Std.U8 64#usize)
  (fixed1 : latent.Fixed) (gk : Std.Usize) (d : draw.Draw) :
  Result (session.Drawn × draw.Draw)
  := do
  let shifts ← session.toss_of toss key1.id gk
  let s ← lift (Array.to_slice toss)
  let rot ← rotation.Rotation.expand s key1.id gk
  let (latent1, d1) ← latent.draw d fixed1 shifts rot
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I128)
      latent1.g { «end» := ring.N }
  let (nonce1, d2) ← nonce.build d1 g.samplers g.public key1.tested s1
  ok ({ latent := latent1, nonce := nonce1 }, d2)

/-- [glaze::session::put_cells]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.put_cells_loop.body
  (cells : Slice (Array Std.U16 256#usize)) (pad : Slice Std.U16)
  (mask : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (vals : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some x =>
    let i ← x / 256#usize
    let i1 ← x % 256#usize
    let a ← Slice.index_usize cells i
    let i2 ← Array.index_usize a i1
    let i3 ← Slice.index_usize pad x
    let i4 ← i2 + i3
    let i5 ← lift (i4 &&& mask)
    let i6 ← lift (UScalar.cast .U64 i5)
    let vals1 ← alloc.vec.Vec.push vals i6
    ok (cont (iter1, vals1))

/-- [glaze::session::put_cells]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.put_cells_loop
  (iter : core.ops.range.Range Std.Usize)
  (cells : Slice (Array Std.U16 256#usize)) (pad : Slice Std.U16)
  (vals : alloc.vec.Vec Std.U64) (mask : Std.U16) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, vals1) => session.put_cells_loop.body cells pad mask iter1
      vals1)
    (iter, vals)

/-- [glaze::session::put_cells]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.put_cells
  (out : alloc.vec.Vec Std.U8) (cells : Slice (Array Std.U16 256#usize))
  (pad : Slice Std.U16) (k_rows : Std.Usize) (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← k_rows * 256#usize
  let vals := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 ← 1#u16 <<< bits
  let mask ← i1 - 1#u16
  let i2 ← k_rows * 256#usize
  let vals1 ←
    session.put_cells_loop { start := 0#usize, «end» := i2 } cells pad vals
      mask
  let s := alloc.vec.Vec.deref vals1
  session.pack_bits s bits out

/-- [glaze::session::{glaze::session::Pool}::commit]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.commit_loop.body
  (key1 : session.Key) (v : alloc.vec.Vec latent.Fixed)
  (toss : Array Std.U8 64#usize) (f : params.Format) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.I64 2#usize) (i3 : Std.I64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize)
  (bits : Std.U32) (i8 : Std.Usize) (i9 : Std.U8) (i10 : Std.I64)
  (i11 : Std.I64) (d : params.Derived) (p : fips.Public) (t : steer.Table)
  (s : nonce.Samplers) (p1 : glaze_proof.params.Params) (i12 : Std.Usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o1 : Option (Array Std.U8 65#usize)) (me : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I64 256#usize)) (i13 : Std.I64)
  (t1 : key.Tested) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.Usize) (a1 : Array Std.U8 64#usize)
  (o2 : Option list.List) (id : Array Std.U8 32#usize) (b : Std.Usize)
  (pad_seed : zeroize.Zeroizing (Array Std.U8 32#usize)) (k_rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (d1 : draw.Draw)
  (out : alloc.vec.Vec Std.U8) (drawn : alloc.vec.Vec session.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec session.Drawn)) ((alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec session.Drawn)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (out, drawn))
  | some k =>
    let i14 ← b * i12
    let gk ← i14 + k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice latent.Fixed)
        v gk
    let (one, d2) ←
      session.draw_attempt
        {
          row :=
            {
              format := f,
              t := i,
              n := i1,
              signers := i2,
              widths := a,
              dev1 := i3,
              dev2 := i4,
              b := i5,
              level := i6,
              chain := i7,
              cell_bits := bits,
              per_block := i8,
              number := i9,
              dev0 := i10,
              bar := i11
            },
          derived := d,
          «public» := p,
          steering := t,
          samplers := s,
          proof := p1,
          per_block := i12,
          centre := o,
          «name» := o1
        }
        {
          id := me,
          share := v1,
          scale := i13,
          tested := t1,
          pairs := v2,
          set := v3,
          group := a1,
          list := o2
        } toss f1 gk d1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pad_seed
    let pad ← session.cell_pad id key1.id b a2 k k_rows bits
    let s1 := alloc.vec.Vec.deref one.nonce.cells
    let s2 := alloc.vec.Vec.deref pad
    let out1 ← session.put_cells out s1 s2 k_rows bits
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes) pad
    let drawn1 ← alloc.vec.Vec.push drawn one
    ok (cont (iter1, d2, out1, drawn1))

/-- [glaze::session::{glaze::session::Pool}::commit]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.commit_loop
  (key1 : session.Key) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec latent.Fixed) (toss : Array Std.U8 64#usize)
  (f : params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (bits : Std.U32) (i8 : Std.Usize)
  (i9 : Std.U8) (i10 : Std.I64) (i11 : Std.I64) (d : params.Derived)
  (p : fips.Public) (t : steer.Table) (s : nonce.Samplers)
  (p1 : glaze_proof.params.Params) (i12 : Std.Usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o1 : Option (Array Std.U8 65#usize)) (me : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I64 256#usize)) (i13 : Std.I64)
  (t1 : key.Tested) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.Usize) (a1 : Array Std.U8 64#usize)
  (o2 : Option list.List) (id : Array Std.U8 32#usize) (b : Std.Usize)
  (d1 : draw.Draw) (pad_seed : zeroize.Zeroizing (Array Std.U8 32#usize))
  (out : alloc.vec.Vec Std.U8) (drawn : alloc.vec.Vec session.Drawn)
  (k_rows : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec session.Drawn))
  := do
  loop
    (fun (iter1, d2, out1, drawn1) => session.Pool.commit_loop.body key1 v toss
      f i i1 i2 a i3 i4 i5 i6 i7 bits i8 i9 i10 i11 d p t s p1 i12 o o1 me v1
      i13 t1 v2 v3 a1 o2 id b pad_seed k_rows iter1 d2 out1 drawn1)
    (iter, d1, out, drawn)

/-- [glaze::session::{glaze::session::Pool}::commit]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.commit
  (self : session.Pool) (g : session.Group) (key1 : session.Key)
  (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← session.Reader.u16 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← lift (UScalar.cast .Usize val1)
      let r5 ← session.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val
            self.id
        if b1
        then ok (core.result.Result.Err session.Abort.Coordinator, self)
        else
          if b >= self.blocks
          then ok (core.result.Result.Err session.Abort.Coordinator, self)
          else
            let b2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                session.Block) self.state b
            let b3 : Bool ←
              match b2 with
              | session.Block.Fresh => ok true
              | session.Block.Committed _ _ _ => ok false
              | session.Block.Bound _ _ => ok false
              | session.Block.Proved _ _ _ _ _ => ok false
              | session.Block.Used => ok false
            if b3
            then
              match self.toss with
              | none =>
                ok (core.result.Result.Err session.Abort.Coordinator, self)
              | some toss =>
                let s ← lift (Array.to_slice seed)
                let s1 ← lift (Array.to_slice val)
                let i ← lift (UScalar.cast .U16 key1.id)
                let a ← lift (core.num.U16.to_le_bytes i)
                let s2 ← lift (Array.to_slice a)
                let i1 ← lift (UScalar.cast .U16 b)
                let a1 ← lift (core.num.U16.to_le_bytes i1)
                let s3 ← lift (Array.to_slice a1)
                let s4 ←
                  lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
                let d ← draw.Draw.new (Rust.toStr "glaze/commit") s4
                let (a2, d1) ← draw.Draw.key d
                let pad_seed ←
                  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    a2
                let a3 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    pad_seed
                let a4 ← session.pad_commit val key1.id b a3
                let cm ←
                  ct.open (Array.Insts.CoreMarkerCopy 64#usize
                    core.marker.CopyU8) a4
                let s5 ← lift (Array.to_slice cm)
                let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
                let drawn :=
                  alloc.vec.Vec.with_capacity session.Drawn g.per_block
                let k_rows ← params.Format.k g.row.format
                let (out1, drawn1) ←
                  session.Pool.commit_loop key1
                    { start := 0#usize, «end» := g.per_block } self.fixed
                    toss.seed g.row.format g.row.t g.row.n g.row.signers
                    g.row.widths g.row.dev1 g.row.dev2 g.row.b g.row.level
                    g.row.chain g.row.cell_bits g.row.per_block g.row.number
                    g.row.dev0 g.row.bar g.derived g.public g.steering
                    g.samplers g.proof g.per_block g.centre g.name key1.id
                    key1.share key1.scale key1.tested key1.pairs key1.set
                    key1.group key1.list val b d1 pad_seed out drawn k_rows
                let (_, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice session.Block)
                    self.state b
                let v :=
                  index_mut_back (session.Block.Committed drawn1 pad_seed cm)
                ok (core.result.Result.Ok out1, { self with state := v })
            else ok (core.result.Result.Err session.Abort.Coordinator, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r6, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
    ok (r3, self)

/-- [glaze::session::{glaze::session::Signer}::commit_on]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.commit_on
  (self : session.Signer) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.commit p g self.key msg seed
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::{glaze::session::Signer}::commit]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.commit
  (self : session.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let seed ← session.hedged self.key session.step.COMMIT msg fresh
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  session.Signer.commit_on self msg a

/-- [glaze::session::{glaze::session::Pool}::reveal]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.reveal
  (self : session.Pool) (g : session.Group) (msg : Slice Std.U8)
  (approved : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← session.Reader.u16 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← lift (UScalar.cast .Usize val1)
      let (r5, r6) ← session.Reader.u32 r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let len ← lift (UScalar.cast .Usize val2)
        let (r7, r8) ← session.Reader.take r6 len
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i := alloc.vec.Vec.len self.set
          let (r9, r10) ← session.Reader.arrays 64#usize r8 i
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i1 ← session.Group.cells_bytes g
            let i2 ← g.per_block * i1
            let (r11, r12) ← session.Reader.take r10 i2
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let sums ← alloc.slice.Slice.to_vec core.clone.CloneU8 val5
              let r13 ← session.Reader.done r12
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let b1 ←
                  core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                    val self.id
                if b1
                then
                  ok (core.result.Result.Err session.Abort.Coordinator, self)
                else
                  if b >= self.blocks
                  then
                    ok (core.result.Result.Err session.Abort.Coordinator, self)
                  else
                    let b2 ←
                      core.cmp.impls.PartialEqShared.ne
                        (Slice.Insts.CoreCmpPartialEqSlice
                        core.cmp.PartialEqU8) val3 approved
                    if b2
                    then
                      ok (core.result.Result.Err session.Abort.Coordinator,
                        self)
                    else
                      match self.toss with
                      | none =>
                        ok (core.result.Result.Err session.Abort.Coordinator,
                          self)
                      | some toss =>
                        let b3 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice
                            session.Block) self.state b
                        match b3 with
                        | session.Block.Fresh =>
                          ok (core.result.Result.Err session.Abort.Coordinator,
                            self)
                        | session.Block.Committed _ _ cm =>
                          let a ←
                            alloc.vec.Vec.index
                              (core.slice.index.SliceIndexUsizeSlice (Array
                              Std.U8 64#usize)) val4 self.place
                          let b4 ←
                            core.array.equality.PartialEqArray.ne
                              core.cmp.PartialEqU8 a cm
                          if b4
                          then
                            ok (core.result.Result.Err
                              session.Abort.Coordinator, self)
                          else
                            let (b5, index_mut_back) ←
                              alloc.vec.Vec.index_mut
                                (core.slice.index.SliceIndexUsizeSlice
                                session.Block) self.state b
                            let (b6, b7) :=
                              core.mem.replace b5 session.Block.Used
                            match b6 with
                            | session.Block.Fresh =>
                              let v := index_mut_back b7
                              ok (core.result.Result.Err
                                session.Abort.Coordinator,
                                { self with state := v })
                            | session.Block.Committed drawn pad_seed _ =>
                              let mu ← fips.mu g.public val3
                              let s := alloc.vec.Vec.deref self.set
                              let s1 := alloc.vec.Vec.deref val4
                              let s2 := alloc.vec.Vec.deref sums
                              let content ←
                                session.content_of val toss.seed b s mu s1 s2
                              let v := index_mut_back b7
                              let (_, index_mut_back1) ←
                                alloc.vec.Vec.index_mut
                                  (core.slice.index.SliceIndexUsizeSlice
                                  session.Block) v b
                              let a1 ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                  (Array.Insts.ZeroizeZeroize 32#usize
                                  (zeroize.Zeroize.Blanket
                                  U8.Insts.ZeroizeDefaultIsZeroes)) pad_seed
                              let s3 ← lift (Array.to_slice a1)
                              let v1 ←
                                alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                              let v2 :=
                                index_mut_back1 (session.Block.Bound drawn
                                  {
                                    content,
                                    mu,
                                    sums,
                                    cms := val4,
                                    picks :=
                                      (alloc.vec.Vec.new (Option steer.Pick)),
                                    scores :=
                                      (alloc.vec.Vec.new glaze_proof.field.Fp)
                                  })
                              ok (core.result.Result.Ok v1,
                                { self with state := v2 })
                            | session.Block.Bound _ _ =>
                              let v := index_mut_back b7
                              ok (core.result.Result.Err
                                session.Abort.Coordinator,
                                { self with state := v })
                            | session.Block.Proved _ _ _ _ _ =>
                              let v := index_mut_back b7
                              ok (core.result.Result.Err
                                session.Abort.Coordinator,
                                { self with state := v })
                            | session.Block.Used =>
                              let v := index_mut_back b7
                              ok (core.result.Result.Err
                                session.Abort.Coordinator,
                                { self with state := v })
                        | session.Block.Bound _ _ =>
                          ok (core.result.Result.Err session.Abort.Coordinator,
                            self)
                        | session.Block.Proved _ _ _ _ _ =>
                          ok (core.result.Result.Err session.Abort.Coordinator,
                            self)
                        | session.Block.Used =>
                          ok (core.result.Result.Err session.Abort.Coordinator,
                            self)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r14 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    session.Abort) residual
                ok (r14, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r13 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
                  residual
              ok (r13, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r11 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
                residual
            ok (r11, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
              residual
          ok (r9, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r7, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
    ok (r3, self)

/-- [glaze::session::{glaze::session::Signer}::reveal]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.reveal
  (self : session.Signer) (msg : Slice Std.U8) (approved : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.reveal p g msg approved
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::{glaze::session::Pool}::opened]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.opened_loop.body
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.Usize) (b : Std.Usize)
  (seeds : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (made : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done made)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let a1 ← Slice.index_usize seeds l
    let a2 ← session.pad_commit a i b a1
    let made1 ← alloc.vec.Vec.push made a2
    ok (cont (iter1, made1))

/-- [glaze::session::{glaze::session::Pool}::opened]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.opened_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.Usize) (b : Std.Usize)
  (seeds : Slice (Array Std.U8 32#usize))
  (made : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, made1) => session.Pool.opened_loop.body a v b seeds iter1
      made1)
    (iter, made)

/-- [glaze::session::{glaze::session::Pool}::opened]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.opened
  (self : session.Pool) (g : session.Group) (b : Std.Usize)
  (bound : session.Bound) (seeds : Slice (Array Std.U8 32#usize)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U16
    256#usize))) session.Abort)
  := do
  let t := alloc.vec.Vec.len self.set
  let made := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) t
  let made1 ←
    session.Pool.opened_loop { start := 0#usize, «end» := t } self.id 
      self.set b seeds made
  let s := alloc.vec.Vec.deref made1
  let s1 := alloc.vec.Vec.deref bound.cms
  let miss ← session.first_miss s s1 t
  if miss < t
  then let a ← session.Pool.blame self miss
       ok (core.result.Result.Err a)
  else
    let s2 := alloc.vec.Vec.deref self.set
    let s3 := alloc.vec.Vec.deref bound.sums
    let o ← session.open_sums g self.id s2 b s3 seeds
    core.option.Option.ok_or o session.Abort.Malformed

/-- [glaze::session::steer_all]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.steer_all_loop.body
  (t : steer.Table) (mu : Array Std.U8 64#usize)
  (opened : Slice (alloc.vec.Vec (Array Std.U16 256#usize))) (t1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option steer.Pick))) (alloc.vec.Vec (Option steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize opened k
    let s := alloc.vec.Vec.deref v
    let o1 ← steer.steer t mu s t1
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [glaze::session::steer_all]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.steer_all_loop
  (iter : core.ops.range.Range Std.Usize) (t : steer.Table)
  (mu : Array Std.U8 64#usize)
  (opened : Slice (alloc.vec.Vec (Array Std.U16 256#usize))) (t1 : Std.Usize)
  (out : alloc.vec.Vec (Option steer.Pick)) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  loop
    (fun (iter1, out1) => session.steer_all_loop.body t mu opened t1 iter1
      out1)
    (iter, out)

/-- [glaze::session::steer_all]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.steer_all
  (g : session.Group) (mu : Array Std.U8 64#usize)
  (opened : Slice (alloc.vec.Vec (Array Std.U16 256#usize))) (t : Std.Usize) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  let out := alloc.vec.Vec.with_capacity (Option steer.Pick) g.per_block
  session.steer_all_loop { start := 0#usize, «end» := g.per_block } g.steering
    mu opened t out

/-- [glaze::session::sent_score]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.sent_score
  (g : session.Group) (key1 : session.Key) (shift : Std.I64)
  (c : Array Std.I64 256#usize) (latent1 : latent.Latent)
  (e : glaze_proof.field.Fp) (d : draw.Draw) :
  Result ((core.result.Result glaze_proof.field.Fp session.Abort) × draw.Draw)
  := do
  let o ← score.pad key1.tested.kappa c g.derived.b
  match o with
  | none => ok (core.result.Result.Err session.Abort.Nobody, d)
  | some p =>
    let (kc, _) := p
    let theta ← score.padded g.derived kc g.derived.b latent1
    let (i, d1) ← score.dithered d theta
    let units ← i + shift
    let f ← glaze_proof.field.Fp.from_i64 units
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add e f
    let f2 ← ct.open glaze_proof.field.Fp.Insts.CoreMarkerCopy f1
    ok (core.result.Result.Ok f2, d1)

/-- [glaze::session::{glaze::session::Pool}::scores]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.scores_loop.body
  (v : alloc.vec.Vec session.Coin) (r : params.Row) (d : params.Derived)
  (p : fips.Public) (t : steer.Table) (s : nonce.Samplers)
  (p1 : glaze_proof.params.Params) (i : Std.Usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o1 : Option (Array Std.U8 65#usize)) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I64 256#usize)) (i2 : Std.I64)
  (t1 : key.Tested) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize)
  (o2 : Option list.List) (shift : Std.I64) (b : Std.Usize)
  (drawn : Slice session.Drawn) (picks : alloc.vec.Vec (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (d1 : draw.Draw)
  (scores : alloc.vec.Vec glaze_proof.field.Fp) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec glaze_proof.field.Fp) × Bool) ((alloc.vec.Vec
    glaze_proof.field.Fp) × Bool))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (scores, fit))
  | some k =>
    if fit
    then
      let i3 ← b * i
      let i4 ← i3 + k
      let c ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          session.Coin) v i4
      let o4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          steer.Pick)) picks k
      let (d2, o5) ←
        match o4 with
        | none =>
          do
          let f ← glaze_proof.field.Fp.new 0#u64
          ok (d1, core.result.Result.Ok f)
        | some pk =>
          do
          let d3 ← Slice.index_usize drawn k
          let (o6, d4) ←
            session.sent_score
              {
                row := r,
                derived := d,
                «public» := p,
                steering := t,
                samplers := s,
                proof := p1,
                per_block := i,
                centre := o,
                «name» := o1
              }
              {
                id := i1,
                share := v1,
                scale := i2,
                tested := t1,
                pairs := v2,
                set := v3,
                group := a,
                list := o2
              } shift pk.c d3.latent c.e d1
          ok (d4, o6)
      match o5 with
      | core.result.Result.Ok o6 =>
        let scores1 ← alloc.vec.Vec.push scores o6
        ok (cont (iter1, d2, scores1, true))
      | core.result.Result.Err _ => ok (cont (iter1, d2, scores, false))
    else ok (cont (iter1, d1, scores, false))

/-- [glaze::session::{glaze::session::Pool}::scores]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.scores_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec session.Coin)
  (r : params.Row) (d : params.Derived) (p : fips.Public) (t : steer.Table)
  (s : nonce.Samplers) (p1 : glaze_proof.params.Params) (i : Std.Usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o1 : Option (Array Std.U8 65#usize)) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.I64 256#usize)) (i2 : Std.I64)
  (t1 : key.Tested) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize)
  (o2 : Option list.List) (shift : Std.I64) (b : Std.Usize)
  (drawn : Slice session.Drawn) (picks : alloc.vec.Vec (Option steer.Pick))
  (d1 : draw.Draw) (scores : alloc.vec.Vec glaze_proof.field.Fp) (fit : Bool) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × Bool)
  := do
  loop
    (fun (iter1, d2, scores1, fit1) => session.Pool.scores_loop.body v r d p t
      s p1 i o o1 i1 v1 i2 t1 v2 v3 a o2 shift b drawn picks iter1 d2 scores1
      fit1)
    (iter, d1, scores, fit)

/-- [glaze::session::{glaze::session::Pool}::scores]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.scores
  (self : session.Pool) (g : session.Group) (key1 : session.Key)
  (shift : Std.I64) (b : Std.Usize) (drawn : Slice session.Drawn)
  (bound : session.Bound) (seeds : Slice (Array Std.U8 32#usize))
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result ((alloc.vec.Vec (Option steer.Pick)) ×
    (alloc.vec.Vec glaze_proof.field.Fp)) session.Abort)
  := do
  let b1 ← alloc.vec.Vec.is_empty Global bound.picks
  if b1
  then
    let r ← session.Pool.opened self g b bound seeds
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let i := alloc.vec.Vec.len self.set
      let picks ← session.steer_all g bound.mu s i
      let i1 ← lift (UScalar.cast .U16 key1.id)
      let me ← lift (core.num.U16.to_le_bytes i1)
      let s1 ← lift (Array.to_slice seed)
      let s2 ← lift (Array.to_slice self.id)
      let s3 ← lift (Array.to_slice me)
      let i2 ← lift (UScalar.cast .U16 b)
      let a ← lift (core.num.U16.to_le_bytes i2)
      let s4 ← lift (Array.to_slice a)
      let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
      let d ← draw.Draw.new (Rust.toStr "glaze/score") s5
      let scores :=
        alloc.vec.Vec.with_capacity glaze_proof.field.Fp g.per_block
      let (scores1, fit) ←
        session.Pool.scores_loop { start := 0#usize, «end» := g.per_block }
          self.coins g.row g.derived g.public g.steering g.samplers g.proof
          g.per_block g.centre g.name key1.id key1.share key1.scale key1.tested
          key1.pairs key1.set key1.group key1.list shift b drawn picks d scores
          true
      if fit
      then ok (core.result.Result.Ok (picks, scores1))
      else ok (core.result.Result.Err session.Abort.Nobody)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (Option steer.Pick)) × (alloc.vec.Vec
        glaze_proof.field.Fp)) (core.convert.FromSame session.Abort) residual
  else ok (core.result.Result.Err session.Abort.Coordinator)

/-- [glaze::session::{glaze::session::Pool}::score]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.score
  (self : session.Pool) (g : session.Group) (key1 : session.Key)
  (shift : Std.I64) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← session.Reader.u16 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← lift (UScalar.cast .Usize val1)
      let i := alloc.vec.Vec.len self.set
      let (r5, r6) ← session.Reader.arrays 32#usize r4 i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← session.Reader.done r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b1 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val
              self.id
          if b1
          then ok (core.result.Result.Err session.Abort.Coordinator, self)
          else
            if b >= self.blocks
            then ok (core.result.Result.Err session.Abort.Coordinator, self)
            else
              let b2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  session.Block) self.state b
              let made ←
                match b2 with
                | session.Block.Fresh =>
                  ok (core.result.Result.Err session.Abort.Coordinator)
                | session.Block.Committed _ _ _ =>
                  ok (core.result.Result.Err session.Abort.Coordinator)
                | session.Block.Bound drawn bound =>
                  let s := alloc.vec.Vec.deref drawn
                  let s1 := alloc.vec.Vec.deref val2
                  session.Pool.scores self g key1 shift b s bound s1 seed
                | session.Block.Proved _ _ _ _ _ =>
                  ok (core.result.Result.Err session.Abort.Coordinator)
                | session.Block.Used =>
                  ok (core.result.Result.Err session.Abort.Coordinator)
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch made
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (picks, scores) := val3
                let i1 ← g.per_block * session.FP_BYTES
                let out := alloc.vec.Vec.with_capacity Std.U8 i1
                let s := alloc.vec.Vec.deref scores
                let out1 ← session.put_fps out s
                let (b3, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice session.Block)
                    self.state b
                match b3 with
                | session.Block.Fresh =>
                  let v := index_mut_back session.Block.Fresh
                  ok (core.result.Result.Ok out1, { self with state := v })
                | session.Block.Committed _ _ _ =>
                  let v := index_mut_back b3
                  ok (core.result.Result.Ok out1, { self with state := v })
                | session.Block.Bound v bound =>
                  let v1 :=
                    index_mut_back (session.Block.Bound v
                      { bound with picks, scores })
                  ok (core.result.Result.Ok out1, { self with state := v1 })
                | session.Block.Proved _ _ _ _ _ =>
                  let v := index_mut_back b3
                  ok (core.result.Result.Ok out1, { self with state := v })
                | session.Block.Used =>
                  let v := index_mut_back session.Block.Used
                  ok (core.result.Result.Ok out1, { self with state := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    session.Abort) residual
                ok (r8, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r8 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
              residual
          ok (r8, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r7, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
    ok (r3, self)

/-- [glaze::session::{glaze::session::Signer}::score_on]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.score_on
  (self : session.Signer) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let shift ← session.Signer.shift self
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.score p g self.key shift msg seed
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::{glaze::session::Signer}::score]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.score
  (self : session.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let seed ← session.hedged self.key session.step.SCORE msg fresh
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  session.Signer.score_on self msg a

/-- [glaze::session::view_of]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.view_of
  (content : Array Std.U8 64#usize) (k : Std.Usize)
  (sent : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice content)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U16 k)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  session.put_fp out1 sent

/-- [glaze::session::head_of]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.head_of
  (g : session.Group) (content : Array Std.U8 64#usize) (pick : steer.Pick) :
  Result (Array Std.U8 64#usize)
  := do
  let b := core.option.Option.is_none g.name
  if b
  then ok content
  else
    let s ← lift (Array.to_slice content)
    let s1 ← params.Format.set g.row.format
    let p ← mldsa.params.Set.params s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) pick.c_tilde
        { «end» := p.hash }
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s2 ]))
    session.digest (Rust.toStr "glaze/pick-view") s3

/-- [glaze::session::{glaze::session::Pool}::open_leaf]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.open_leaf
  (self : session.Pool) (g : session.Group) (key1 : session.Key)
  (shift : Std.I64) (b : Std.Usize) (k : Std.Usize) (rho : Std.I128)
  (bound : session.Bound) (sent : Slice glaze_proof.field.Fp)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array
    glaze_proof.field.Fp 4#usize)) session.Abort)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      steer.Pick)) bound.picks k
  let o1 ← core.option.Option.as_ref o
  let r ← core.option.Option.ok_or o1 session.Abort.Coordinator
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f ← Slice.index_usize sent self.place
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) bound.scores k
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp f f1
    if b1
    then ok (core.result.Result.Err session.Abort.Coordinator)
    else
      let b2 ← session.in_window g sent
      if b2
      then
        let i ← b * g.per_block
        let gk ← i + k
        let o2 ← core.option.Option.as_ref self.toss
        let r1 ← core.option.Option.ok_or o2 session.Abort.Coordinator
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let coin ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              session.Coin) self.coins gk
          let f2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              latent.Fixed) self.fixed gk
          let pre ← session.pre_of f2 key1.tested coin
          let context ← session.block_context self.id key1.id b
          let s := alloc.vec.Vec.deref context
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
              32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) self.block_seeds
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) v b
          let r2 ← glaze_proof.proof.leaf g.proof s a pre
          match r2 with
          | core.result.Result.Ok values =>
            let links ← link.share coin val1.lambda
            let s1 ← lift (Array.to_slice links)
            ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s1
            let s2 := alloc.vec.Vec.deref values
            ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s2
            let a1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 64#usize)) self.block_digests b
            let s3 ← lift (Array.to_slice a1)
            ct.open_slice core.marker.CopyU8 s3
            let «public» ← session.Public.new g self.id val1 key1.id b k val.c
            let f3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                glaze_proof.field.Fp) bound.scores k
            let a2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 64#usize)) self.block_digests b
            let s4 := alloc.vec.Vec.deref values
            let i1 ← fixed.FRAC - params.RADIUS_BITS
            let i2 ← i1 - 1#u32
            let half ← 1#i128 <<< i2
            let i3 ← rho + half
            let i4 ← fixed.FRAC - params.RADIUS_BITS
            let i5 ← i3 >>> i4
            let radius ← lift (IScalar.hcast .U32 i5)
            let s5 ← lift (Array.to_slice «public».party)
            let s6 ← lift (Array.to_slice bound.content)
            let s7 := alloc.vec.Vec.deref «public».rotation
            let i6 ← lift (IScalar.hcast .U64 g.derived.b)
            let f4 ← glaze_proof.field.Fp.from_i64 g.derived.half_b2_units
            let i7 ← lift (IScalar.hcast .U64 g.derived.m0)
            let s8 := alloc.vec.Vec.deref «public».context
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) self.block_seeds
            let a3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 32#usize)) v1 b
            let r3 ←
              session.argue g shift
                {
                  party := s5,
                  content := s6,
                  attempt := «public».attempt,
                  challenge := «public».challenge,
                  rotation := s7,
                  shifts := «public».shifts,
                  low := tables.LOW,
                  high := tables.HIGH,
                  link_challenge := «public».link,
                  sent := f3,
                  links,
                  b_scaled := i6,
                  half_b2 := f4,
                  multiplier := i7,
                  block_context := s8,
                  block := a2,
                  opened := s4
                } pre radius a3 seed
            match r3 with
            | core.result.Result.Ok proof =>
              let a4 ← session.head_of g bound.content val
              let f5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  glaze_proof.field.Fp) bound.scores k
              let out ← session.view_of a4 k f5
              let s9 ← lift (Array.to_slice links)
              let out1 ← session.put_fps out s9
              let s10 := alloc.vec.Vec.deref values
              let out2 ← session.put_fps out1 s10
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes))) self.salts
              let v3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.U8)) v2 gk
              let s11 := alloc.vec.Vec.deref v3
              let out3 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s11
              let i8 ← self.blocks + gk
              let v4 ← tree.Tree.path self.tree i8
              let s12 := alloc.vec.Vec.deref v4
              let out4 ← session.put_digests out3 s12
              let a5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array Std.U8 64#usize)) self.block_digests b
              let s13 ← lift (Array.to_slice a5)
              let out5 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s13
              let v5 ← tree.Tree.path self.tree b
              let s14 := alloc.vec.Vec.deref v5
              let out6 ← session.put_digests out5 s14
              let i9 := alloc.vec.Vec.len proof
              let i10 ← lift (UScalar.cast .U32 i9)
              let a6 ← lift (core.num.U32.to_le_bytes i10)
              let s15 ← lift (Array.to_slice a6)
              let out7 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s15
              let s16 := alloc.vec.Vec.deref proof
              let out8 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out7 s16
              ok (core.result.Result.Ok (out8, links))
            | core.result.Result.Err _ =>
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (zeroize.Zeroize.Blanket
                  glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
              ok (core.result.Result.Err session.Abort.Nobody)
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err session.Abort.Nobody)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × (Array glaze_proof.field.Fp 4#usize))
            (core.convert.FromSame session.Abort) residual
      else ok (core.result.Result.Err session.Abort.Coordinator)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (Array glaze_proof.field.Fp 4#usize))
      (core.convert.FromSame session.Abort) residual

/-- [glaze::session::{glaze::session::Pool}::prove]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.prove
  (self : session.Pool) (g : session.Group) (key1 : session.Key)
  (shift : Std.I64) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← session.Reader.u16 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← lift (UScalar.cast .Usize val1)
      let (r5, r6) ← session.Reader.u16 r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let k ← lift (UScalar.cast .Usize val2)
        let i := alloc.vec.Vec.len self.set
        let (r7, r8) ← session.Reader.fps r6 i
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r9 ← session.Reader.done r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let b1 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val
                self.id
            if b1
            then ok (core.result.Result.Err session.Abort.Coordinator, self)
            else
              if b >= self.blocks
              then ok (core.result.Result.Err session.Abort.Coordinator, self)
              else
                if k >= g.per_block
                then
                  ok (core.result.Result.Err session.Abort.Coordinator, self)
                else
                  let b2 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      session.Block) self.state b
                  let scored : Bool ←
                    match b2 with
                    | session.Block.Fresh => ok false
                    | session.Block.Committed _ _ _ => ok false
                    | session.Block.Bound _ bound =>
                      do
                      let b3 ← alloc.vec.Vec.is_empty Global bound.picks
                      ok (¬ b3)
                    | session.Block.Proved _ _ _ _ _ => ok false
                    | session.Block.Used => ok false
                  if scored
                  then
                    let (b3, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice session.Block)
                        self.state b
                    let (b4, b5) := core.mem.replace b3 session.Block.Used
                    match b4 with
                    | session.Block.Fresh =>
                      let v := index_mut_back b5
                      ok (core.result.Result.Err session.Abort.Coordinator,
                        { self with state := v })
                    | session.Block.Committed _ _ _ =>
                      let v := index_mut_back b5
                      ok (core.result.Result.Err session.Abort.Coordinator,
                        { self with state := v })
                    | session.Block.Bound drawn bound =>
                      let v := index_mut_back b5
                      let d ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice session.Drawn)
                          drawn k
                      let s := alloc.vec.Vec.deref val3
                      let made ←
                        session.Pool.open_leaf { self with state := v } g key1
                          shift b k d.latent.rho bound s seed
                      let self1 ←
                        session.Pool.wipe { self with state := v } b
                          g.per_block
                      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch made
                      match cf5 with
                      | core.ops.control_flow.ControlFlow.Continue val4 =>
                        let (out, links) := val4
                        let (d1, _) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice
                            session.Drawn) drawn k
                        let (v1, _) ←
                          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                            (Array Std.I64 256#usize)) d1.nonce.y
                        let y ←
                          zeroize.Zeroizing.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (Array.Insts.ZeroizeZeroize 256#usize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes))) v1
                        let (_, index_mut_back1) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice
                            session.Block) self1.state b
                        let v2 :=
                          index_mut_back1 (session.Block.Proved y links bound k
                            val3)
                        ok (core.result.Result.Ok out,
                          { self1 with state := v2 })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r10 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            session.Abort) residual
                        ok (r10, self1)
                    | session.Block.Proved _ _ _ _ _ =>
                      let v := index_mut_back b5
                      ok (core.result.Result.Err session.Abort.Coordinator,
                        { self with state := v })
                    | session.Block.Used =>
                      let v := index_mut_back b5
                      ok (core.result.Result.Err session.Abort.Coordinator,
                        { self with state := v })
                  else
                    ok (core.result.Result.Err session.Abort.Coordinator, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r10 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
                residual
            ok (r10, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
              residual
          ok (r9, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort)
            residual
        ok (r7, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
    ok (r3, self)

/-- [glaze::session::{glaze::session::Signer}::prove_on]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.prove_on
  (self : session.Signer) (msg : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let shift ← session.Signer.shift self
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.prove p g self.key shift msg seed
    ok (r, { self with pool := (some p1) })

/-- [glaze::session::{glaze::session::Signer}::prove]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.prove
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  let i := Slice.len msg
  let named ←
    if i < 36#usize
    then ok msg
    else
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) msg
        { «end» := 36#usize }
  let a := Array.repeat 32#usize 0#u8
  let seed ← session.hedged self.key session.step.PROVE named a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  session.Signer.prove_on self msg a1

/-- [glaze::session::add_share]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_share
  (sum : core.result.Result (Array glaze_proof.field.Fp 4#usize) session.Abort)
  (share : core.result.Result (Array glaze_proof.field.Fp 4#usize)
  session.Abort) :
  Result (core.result.Result (Array glaze_proof.field.Fp 4#usize)
    session.Abort)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch sum
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch share
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let f ← Array.index_usize val 0#usize
      let f1 ← Array.index_usize val1 0#usize
      let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
      let f3 ← Array.index_usize val 1#usize
      let f4 ← Array.index_usize val1 1#usize
      let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
      let f6 ← Array.index_usize val 2#usize
      let f7 ← Array.index_usize val1 2#usize
      let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f6 f7
      let f9 ← Array.index_usize val 3#usize
      let f10 ← Array.index_usize val1 3#usize
      let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f9 f10
      ok (core.result.Result.Ok (Array.make 4#usize [ f2, f5, f8, f11 ]))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array glaze_proof.field.Fp 4#usize) (core.convert.FromSame
        session.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array glaze_proof.field.Fp 4#usize) (core.convert.FromSame
      session.Abort) residual

/-- [glaze::session::read_proved]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.read_proved
  (g : session.Group) (depth : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result session.Proved session.Abort)
  := do
  let r ← session.Reader.new b
  let (r1, r2) ← session.Reader.take r 72#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, r4) ← session.Reader.fps r2 4#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← glaze_proof.relation.LEAF
      let (r5, r6) ← session.Reader.fps r4 i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r7, r8) ← session.Reader.take r6 g.proof.salt_bytes
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r9, r10) ← session.Reader.arrays 64#usize r8 depth
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r11, r12) ← session.Reader.array 64#usize r10
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let (r13, r14) ← session.Reader.arrays 64#usize r12 depth
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let (r15, r16) ← session.Reader.u32 r14
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r15
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  let len ← lift (UScalar.cast .Usize val6)
                  let (r17, r18) ← session.Reader.take r16 len
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r17
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val7 =>
                    let r19 ← session.Reader.done r18
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r19
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let f ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice
                          glaze_proof.field.Fp) val 0#usize
                      let f1 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice
                          glaze_proof.field.Fp) val 1#usize
                      let f2 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice
                          glaze_proof.field.Fp) val 2#usize
                      let f3 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice
                          glaze_proof.field.Fp) val 3#usize
                      ok (core.result.Result.Ok
                        {
                          links := (Array.make 4#usize [ f, f1, f2, f3 ]),
                          opened := val1,
                          salt := val2,
                          path := val3,
                          block := val4,
                          block_path := val5,
                          proof := val7
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        session.Proved (core.convert.FromSame session.Abort)
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      session.Proved (core.convert.FromSame session.Abort)
                      residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    session.Proved (core.convert.FromSame session.Abort)
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  session.Proved (core.convert.FromSame session.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                session.Proved (core.convert.FromSame session.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              session.Proved (core.convert.FromSame session.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.Proved (core.convert.FromSame session.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          session.Proved (core.convert.FromSame session.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Proved (core.convert.FromSame session.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Proved (core.convert.FromSame session.Abort) residual

/-- [glaze::session::{glaze::session::Pool}::check_reply]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.check_reply
  (self : session.Pool) (g : session.Group) (toss : session.Checked)
  (b : Std.Usize) (k : Std.Usize) (content : Array Std.U8 64#usize)
  (pick : steer.Pick) (l : Std.Usize) (sent : glaze_proof.field.Fp)
  (reply : Slice Std.U8) :
  Result (core.result.Result (Array glaze_proof.field.Fp 4#usize)
    session.Abort)
  := do
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.set l
  let a ← session.head_of g content pick
  let view ← session.view_of a k sent
  let i := Slice.len reply
  if i < 72#usize
  then ok (core.result.Result.Err session.Abort.Nobody)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := 72#usize }
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        view ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b1
    then ok (core.result.Result.Err session.Abort.Nobody)
    else
      let i1 ← self.blocks * g.per_block
      let i2 ← self.blocks + i1
      let depth ← tree.depth i2
      let r ← session.read_proved g depth reply
      match r with
      | core.result.Result.Ok p =>
        let context ← session.block_context self.id party b
        let s2 := alloc.vec.Vec.deref context
        let i3 ← lift (UScalar.cast .U64 k)
        let s3 := alloc.vec.Vec.deref p.opened
        let leaf ← glaze_proof.proof.leaf_digest g.proof s2 i3 s3 p.salt
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) self.roots l
        let i4 ← b * g.per_block
        let i5 ← self.blocks + i4
        let i6 ← i5 + k
        let s4 := alloc.vec.Vec.deref p.path
        let b2 ← tree.check a1 leaf i6 s4
        if b2
        then
          let a2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 64#usize)) self.roots l
          let s5 := alloc.vec.Vec.deref p.block_path
          let b3 ← tree.check a2 p.block b s5
          if b3
          then
            let «public» ← session.Public.new g self.id toss party b k pick.c
            let s6 := alloc.vec.Vec.deref p.opened
            let s7 ← lift (Array.to_slice «public».party)
            let s8 ← lift (Array.to_slice content)
            let s9 := alloc.vec.Vec.deref «public».rotation
            let i7 ← lift (IScalar.hcast .U64 g.derived.b)
            let f ← glaze_proof.field.Fp.from_i64 g.derived.half_b2_units
            let i8 ← lift (IScalar.hcast .U64 g.derived.m0)
            let s10 := alloc.vec.Vec.deref «public».context
            let r1 ←
              glaze_proof.proof.verify g.proof
                {
                  party := s7,
                  content := s8,
                  attempt := «public».attempt,
                  challenge := «public».challenge,
                  rotation := s9,
                  shifts := «public».shifts,
                  low := tables.LOW,
                  high := tables.HIGH,
                  link_challenge := «public».link,
                  sent,
                  links := p.links,
                  b_scaled := i7,
                  half_b2 := f,
                  multiplier := i8,
                  block_context := s10,
                  block := p.block,
                  opened := s6
                } p.proof
            match r1 with
            | core.result.Result.Ok _ => ok (core.result.Result.Ok p.links)
            | core.result.Result.Err _ =>
              ok (core.result.Result.Err (session.Abort.Party party))
          else ok (core.result.Result.Err (session.Abort.Party party))
        else ok (core.result.Result.Err (session.Abort.Party party))
      | core.result.Result.Err _ =>
        ok (core.result.Result.Err (session.Abort.Party party))

/-- [glaze::session::add_mask]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.add_mask_loop0.body
  (m : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (masks : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some x =>
    let i ← Slice.index_usize m x
    let i1 ← Slice.index_usize masks x
    let i2 ← i1 + i
    let s ← Slice.update masks x i2
    ok (cont (iter1, s))

/-- [glaze::session::add_mask]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.add_mask_loop0
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.I64)
  (m : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, masks1) => session.add_mask_loop0.body m iter1 masks1)
    (iter, masks)

/-- [glaze::session::add_mask]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.add_mask_loop1.body
  (m : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (masks : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some x =>
    let i ← Slice.index_usize m x
    let i1 ← params.Q - i
    let i2 ← Slice.index_usize masks x
    let i3 ← i2 + i1
    let s ← Slice.update masks x i3
    ok (cont (iter1, s))

/-- [glaze::session::add_mask]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.add_mask_loop1
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.I64)
  (m : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, masks1) => session.add_mask_loop1.body m iter1 masks1)
    (iter, masks)

/-- [glaze::session::add_mask]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.add_mask
  (masks : Slice Std.I64) (m : Slice Std.I64) (up : Bool) :
  Result (Slice Std.I64)
  := do
  if up
  then
    let i := Slice.len masks
    session.add_mask_loop0 { start := 0#usize, «end» := i } masks m
  else
    let i := Slice.len masks
    session.add_mask_loop1 { start := 0#usize, «end» := i } masks m

/-- [glaze::session::respond]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.respond_loop0.body
  (key1 : session.Key) (set : Slice Std.Usize)
  (content : Array Std.U8 64#usize) (gk : Std.Usize) (l_polys : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (masks : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (session.Key × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key1, masks))
  | some l =>
    let other ← Slice.index_usize set l
    if other != key1.id
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) key1.pairs other
      let m ← session.pair_mask a content gk l_polys
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice
          Std.I64) masks ()
      let s1 := alloc.vec.Vec.deref m
      let s2 ← session.add_mask s s1 (other > key1.id)
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes) m
      let masks1 := index_mut_back s2
      ok (cont (iter1, masks1))
    else ok (cont (iter1, masks))

/-- [glaze::session::respond]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : session.Key)
  (set : Slice Std.Usize) (content : Array Std.U8 64#usize) (gk : Std.Usize)
  (l_polys : Std.Usize) (masks : alloc.vec.Vec Std.I64) :
  Result (session.Key × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, masks1) => session.respond_loop0.body key1 set content gk
      l_polys iter1 masks1)
    (iter, masks)

/-- [glaze::session::respond]: loop body 2:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.respond_loop1_loop0.body
  (y : Slice (Array Std.I64 256#usize)) (masks : alloc.vec.Vec Std.I64)
  (inv : Std.U32) (j : Std.Usize) (cs : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some i =>
    let i1 ← Array.index_usize cs i
    let i2 ← mldsa.ring.reduce_signed i1
    let i3 ← mldsa.ring.mul i2 inv
    let share ← lift (UScalar.hcast .I64 i3)
    let a ← Slice.index_usize y j
    let i4 ← Array.index_usize a i
    let i5 ← i4 + share
    let i6 ← j * 256#usize
    let i7 ← i6 + i
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) masks
        i7
    let z ← i5 + i8
    let i9 ← mldsa.ring.reduce_signed z
    let i10 ← lift (UScalar.cast .U64 i9)
    let vals1 ← alloc.vec.Vec.push vals i10
    ok (cont (iter1, vals1))

/-- [glaze::session::respond]: loop 2:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.respond_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I64 256#usize))
  (vals : alloc.vec.Vec Std.U64) (masks : alloc.vec.Vec Std.I64)
  (inv : Std.U32) (j : Std.Usize) (cs : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, vals1) => session.respond_loop1_loop0.body y masks inv j cs
      iter1 vals1)
    (iter, vals)

/-- [glaze::session::respond]: loop body 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.respond_loop1.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (c : Array Std.I64 256#usize)
  (y : Slice (Array Std.I64 256#usize)) (masks : alloc.vec.Vec Std.I64)
  (inv : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (vals : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let cs ← ring.mul_sparse c a
    let vals1 ←
      session.respond_loop1_loop0 { start := 0#usize, «end» := 256#usize } y
        vals masks inv j cs
    ok (cont (iter1, vals1))

/-- [glaze::session::respond]: loop 1:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.respond_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (c : Array Std.I64 256#usize)
  (y : Slice (Array Std.I64 256#usize)) (vals : alloc.vec.Vec Std.U64)
  (masks : alloc.vec.Vec Std.I64) (inv : Std.U32) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, vals1) => session.respond_loop1.body v c y masks inv iter1
      vals1)
    (iter, vals)

/-- [glaze::session::respond]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.respond
  (g : session.Group) (key1 : session.Key) (set : Slice Std.Usize)
  (content : Array Std.U8 64#usize) (gk : Std.Usize)
  (c : Array Std.I64 256#usize) (y : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let l_polys ← params.Format.l g.row.format
  let i ← l_polys * 256#usize
  let vals := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 ← l_polys * 256#usize
  let masks ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let i2 := Slice.len set
  let (key2, masks1) ←
    session.respond_loop0 { start := 0#usize, «end» := i2 } key1 set content gk
      l_polys masks
  let inv ← session.inverse_mod_q key2.scale
  let vals1 ←
    session.respond_loop1 { start := 0#usize, «end» := l_polys } key2.share c y
      vals masks1 inv
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) masks1
  let i3 ← session.Group.response_bytes g
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let s := alloc.vec.Vec.deref vals1
  session.pack_bits s 23#u32 out

/-- [glaze::session::span]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.span
  (msg : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result (Std.Usize × Std.Usize) session.Abort)
  := do
  let (r, r1) ← session.Reader.u32 { b := msg, «at» }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let len ← lift (UScalar.cast .Usize val)
    let (r2, r3) ← session.Reader.take r1 len
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← «at» + 4#usize
      ok (core.result.Result.Ok (i, r3.at))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × Std.Usize) (core.convert.FromSame session.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Std.Usize × Std.Usize) (core.convert.FromSame session.Abort) residual

/-- [glaze::session::spans]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.spans_loop.body
  (msg : Slice Std.U8) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize) (ok1 : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × Std.Usize × Bool) ((alloc.vec.Vec (Std.Usize ×
    Std.Usize)) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at», ok1))
  | some l =>
    let (at1, ok2, iter2, i, i1) ←
      if ok1
      then
        if l != place
        then
          do
          let r ← session.span msg «at»
          let (i2, b, i3, i4) ←
            match r with
            | core.result.Result.Ok s =>
              let (i5, at2) := s
              ok (at2, true, i5, at2)
            | core.result.Result.Err _ => ok («at», false, 0#usize, 0#usize)
          ok (i2, b, iter1, i3, i4)
        else ok («at», true, iter1, 0#usize, 0#usize)
      else ok («at», false, iter1, 0#usize, 0#usize)
    let out1 ← alloc.vec.Vec.push out (i, i1)
    ok (cont (iter2, out1, at1, ok2))

/-- [glaze::session::spans]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.spans_loop
  (iter : core.ops.range.Range Std.Usize) (msg : Slice Std.U8)
  (place : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  («at» : Std.Usize) (ok1 : Bool) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, out1, at1, ok2) => session.spans_loop.body msg place iter1
      out1 at1 ok2)
    (iter, out, «at», ok1)

/-- [glaze::session::spans]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.spans
  (msg : Slice Std.U8) («from» : Std.Usize) (t : Std.Usize) (place : Std.Usize)
  :
  Result (core.result.Result (alloc.vec.Vec (Std.Usize × Std.Usize))
    session.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) t
  let (out1, «at», ok1) ←
    session.spans_loop { start := 0#usize, «end» := t } msg place out «from»
      true
  if ok1
  then
    let i := Slice.len msg
    if «at» = i
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err session.Abort.Malformed)
  else ok (core.result.Result.Err session.Abort.Malformed)

/-- [glaze::session::{glaze::session::Pool}::answer]: loop body 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze.session.Pool.answer_loop.body
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v1 : alloc.vec.Vec session.Coin)
  (v2 : alloc.vec.Vec latent.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (t : tree.Tree) (a1 : Array Std.U8 32#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 64#usize)) (l : session.Link)
  (o : Option session.Checked) (v7 : alloc.vec.Vec session.Block)
  (r : params.Row) (d : params.Derived) (p : fips.Public) (t1 : steer.Table)
  (s : nonce.Samplers) (p1 : glaze_proof.params.Params) (i2 : Std.Usize)
  (o1 : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o2 : Option (Array Std.U8 65#usize)) (msg : Slice Std.U8) (b : Std.Usize)
  (a5 : Array Std.U8 64#usize) (k : Std.Usize)
  (sent : alloc.vec.Vec glaze_proof.field.Fp)
  (replies : alloc.vec.Vec (Std.Usize × Std.Usize)) (toss : session.Checked)
  (pick : steer.Pick) (iter : core.ops.range.Range Std.Usize)
  (sum : core.result.Result (Array glaze_proof.field.Fp 4#usize) session.Abort)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.result.Result
    (Array glaze_proof.field.Fp 4#usize) session.Abort)) (core.result.Result
    (Array glaze_proof.field.Fp 4#usize) session.Abort))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done sum)
  | some l1 =>
    let b1 ← core.result.Result.is_ok sum
    if b1
    then
      if l1 != i
      then
        let (i3, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Std.Usize)) replies l1
        let (_, i4) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Std.Usize)) replies l1
        let reply ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
            { start := i3, «end» := i4 }
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) sent l1
        let share ←
          session.Pool.check_reply
            {
              id := a,
              set := v,
              place := i,
              blocks := i1,
              coins := v1,
              fixed := v2,
              block_seeds := z,
              block_digests := v3,
              salts := z1,
              tree := t,
              toss_secret := a1,
              toss_commit := a2,
              check_secret := a3,
              check_commit := a4,
              roots := v4,
              toss_commits := v5,
              check_commits := v6,
              link := l,
              toss := o,
              state := v7
            }
            {
              row := r,
              derived := d,
              «public» := p,
              steering := t1,
              samplers := s,
              proof := p1,
              per_block := i2,
              centre := o1,
              «name» := o2
            } toss b k a5 pick l1 f reply
        let sum1 ← session.add_share sum share
        ok (cont (iter1, sum1))
      else ok (cont (iter1, sum))
    else ok (cont (iter1, sum))

/-- [glaze::session::{glaze::session::Pool}::answer]: loop 0:
    Source: 'glaze/core/src/session.rs' -/
@[rust_loop]
def _root_.glaze.session.Pool.answer_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec session.Coin) (v2 : alloc.vec.Vec latent.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (t : tree.Tree) (a1 : Array Std.U8 32#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 64#usize)) (l : session.Link)
  (o : Option session.Checked) (v7 : alloc.vec.Vec session.Block)
  (r : params.Row) (d : params.Derived) (p : fips.Public) (t1 : steer.Table)
  (s : nonce.Samplers) (p1 : glaze_proof.params.Params) (i2 : Std.Usize)
  (o1 : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (o2 : Option (Array Std.U8 65#usize)) (msg : Slice Std.U8) (b : Std.Usize)
  (a5 : Array Std.U8 64#usize) (k : Std.Usize)
  (sent : alloc.vec.Vec glaze_proof.field.Fp)
  (replies : alloc.vec.Vec (Std.Usize × Std.Usize)) (toss : session.Checked)
  (pick : steer.Pick)
  (sum : core.result.Result (Array glaze_proof.field.Fp 4#usize) session.Abort)
  :
  Result (core.result.Result (Array glaze_proof.field.Fp 4#usize)
    session.Abort)
  := do
  loop
    (fun (iter1, sum1) => session.Pool.answer_loop.body a v i i1 v1 v2 z v3 z1
      t a1 a2 a3 a4 v4 v5 v6 l o v7 r d p t1 s p1 i2 o1 o2 msg b a5 k sent
      replies toss pick iter1 sum1)
    (iter, sum)

/-- [glaze::session::{glaze::session::Pool}::answer]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Pool.answer
  (self : session.Pool) (g : session.Group) (key1 : session.Key)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Pool)
  := do
  let r ← session.Reader.new msg
  let (r1, r2) ← session.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← session.Reader.u16 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← lift (UScalar.cast .Usize val1)
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val self.id
      if b1
      then ok (core.result.Result.Err session.Abort.Coordinator, self)
      else
        if b >= self.blocks
        then ok (core.result.Result.Err session.Abort.Coordinator, self)
        else
          let b2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              session.Block) self.state b
          let b3 : Bool ←
            match b2 with
            | session.Block.Fresh => ok false
            | session.Block.Committed _ _ _ => ok false
            | session.Block.Bound _ _ => ok false
            | session.Block.Proved _ _ _ _ _ => ok true
            | session.Block.Used => ok false
          if b3
          then
            let (b4, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                session.Block) self.state b
            let (b5, b6) := core.mem.replace b4 session.Block.Used
            match b5 with
            | session.Block.Fresh =>
              let v := index_mut_back b6
              ok (core.result.Result.Err session.Abort.Coordinator,
                { self with state := v })
            | session.Block.Committed _ _ _ =>
              let v := index_mut_back b6
              ok (core.result.Result.Err session.Abort.Coordinator,
                { self with state := v })
            | session.Block.Bound _ _ =>
              let v := index_mut_back b6
              ok (core.result.Result.Err session.Abort.Coordinator,
                { self with state := v })
            | session.Block.Proved y links bound attempt sent =>
              let t := alloc.vec.Vec.len self.set
              let r5 ← session.spans msg r4.at t self.place
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let i ← b * g.per_block
                let gk ← i + attempt
                let o ← core.option.Option.as_ref self.toss
                let r6 ← core.option.Option.ok_or o session.Abort.Coordinator
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let o1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      (Option steer.Pick)) bound.picks attempt
                  let o2 ← core.option.Option.as_ref o1
                  let r7 ←
                    core.option.Option.ok_or o2 session.Abort.Coordinator
                  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf4 with
                  | core.ops.control_flow.ControlFlow.Continue val4 =>
                    let v := index_mut_back b6
                    let sum ←
                      session.Pool.answer_loop { start := 0#usize, «end» := t }
                        self.id self.set self.place self.blocks self.coins
                        self.fixed self.block_seeds self.block_digests
                        self.salts self.tree self.toss_secret self.toss_commit
                        self.check_secret self.check_commit self.roots
                        self.toss_commits self.check_commits self.link
                        self.toss v g.row g.derived g.public g.steering
                        g.samplers g.proof g.per_block g.centre g.name msg b
                        bound.content attempt sent val2 val3 val4
                        (core.result.Result.Ok links)
                    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch sum
                    match cf5 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      let a ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice (Array
                          glaze_proof.field.Fp 4#usize)) val3.links gk
                      let b7 ←
                        core.array.equality.PartialEqArray.ne
                          glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp val5 a
                      if b7
                      then
                        ok (core.result.Result.Err session.Abort.Nobody,
                          { self with state := v })
                      else
                        let s := alloc.vec.Vec.deref self.set
                        let v1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (Array.Insts.ZeroizeZeroize 256#usize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes))) y
                        let s1 := alloc.vec.Vec.deref v1
                        let v2 ←
                          session.respond g key1 s bound.content gk val4.c s1
                        ok (core.result.Result.Ok v2, { self with state := v })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r8 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          session.Abort) residual
                      ok (r8, { self with state := v })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r8 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        session.Abort) residual
                    let v := index_mut_back b6
                    ok (r8, { self with state := v })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r7 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      session.Abort) residual
                  let v := index_mut_back b6
                  ok (r7, { self with state := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    session.Abort) residual
                let v := index_mut_back b6
                ok (r6, { self with state := v })
            | session.Block.Used =>
              let v := index_mut_back b6
              ok (core.result.Result.Err session.Abort.Coordinator,
                { self with state := v })
          else ok (core.result.Result.Err session.Abort.Coordinator, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame session.Abort) residual
    ok (r3, self)

/-- [glaze::session::{glaze::session::Signer}::answer]:
    Source: 'glaze/core/src/session.rs' -/
def _root_.glaze.session.Signer.answer
  (self : session.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) session.Abort) ×
    session.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err session.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← session.Pool.answer p g self.key msg
    ok (r, { self with pool := (some p1) })

end glaze
