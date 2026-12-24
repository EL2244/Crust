-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.AllocSrcVecMod
import Rust.Seed.Funs.Count
import Rust.Seed.Funs.Deal
import Rust.Seed.Funs.Field
import Rust.Seed.Funs.Log
import Rust.Seed.Funs.Open
import Rust.Seed.Funs.Setup
import Rust.Seed.Funs.Source
import Rust.Seed.Funs.Table
import Rust.Seed.Funs.Wire
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::session::{impl core::clone::Clone for varve::session::Step}::clone]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Step.Insts.CoreCloneClone.clone
  (self : session.Step) : Result session.Step := do
  ok self

/-- Trait implementation: [varve::session::{impl core::clone::Clone for varve::session::Step}]
    Source: 'varve/src/session.rs' -/
@[reducible]
def _root_.varve.session.Step.Insts.CoreCloneClone : core.clone.Clone session.Step := {
  clone := session.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve::session::{impl core::marker::Copy for varve::session::Step}]
    Source: 'varve/src/session.rs' -/
@[reducible]
def _root_.varve.session.Step.Insts.CoreMarkerCopy : core.marker.Copy session.Step := {
  cloneInst := session.Step.Insts.CoreCloneClone
}

/-- [varve::session::{impl core::fmt::Debug for varve::session::Step}::fmt]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Step.Insts.CoreFmtDebug.fmt
  (self : session.Step) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | session.Step.Join => core.fmt.Formatter.write_str f (Rust.toStr "Join")
  | session.Step.Deal => core.fmt.Formatter.write_str f (Rust.toStr "Deal")
  | session.Step.State => core.fmt.Formatter.write_str f (Rust.toStr "State")
  | session.Step.Answer => core.fmt.Formatter.write_str f (Rust.toStr "Answer")
  | session.Step.File => core.fmt.Formatter.write_str f (Rust.toStr "File")
  | session.Step.Echo => core.fmt.Formatter.write_str f (Rust.toStr "Echo")
  | session.Step.Coin => core.fmt.Formatter.write_str f (Rust.toStr "Coin")
  | session.Step.Spread => core.fmt.Formatter.write_str f (Rust.toStr "Spread")
  | session.Step.Gather => core.fmt.Formatter.write_str f (Rust.toStr "Gather")
  | session.Step.Show => core.fmt.Formatter.write_str f (Rust.toStr "Show")

/-- Trait implementation: [varve::session::{impl core::fmt::Debug for varve::session::Step}]
    Source: 'varve/src/session.rs' -/
@[reducible]
def _root_.varve.session.Step.Insts.CoreFmtDebug : core.fmt.Debug session.Step := {
  fmt := session.Step.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [varve::session::{impl core::marker::StructuralPartialEq for varve::session::Step}]
    Source: 'varve/src/session.rs' -/
@[reducible]
def _root_.varve.session.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq session.Step := {
}

/-- [varve::session::{impl core::cmp::PartialEq<varve::session::Step> for varve::session::Step}::eq]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Step.Insts.CoreCmpPartialEqStep.eq
  (self : session.Step) (other : session.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [varve::session::{impl core::cmp::PartialEq<varve::session::Step> for varve::session::Step}]
    Source: 'varve/src/session.rs' -/
@[reducible]
impl_def session.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq
  session.Step session.Step := {
  eq := session.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    session.Step.Insts.CoreCmpPartialEqStep
}

/-- [varve::session::{impl core::cmp::Eq for varve::session::Step}::assert_fields_are_eq]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : session.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [varve::session::{impl core::cmp::Eq for varve::session::Step}]
    Source: 'varve/src/session.rs' -/
@[reducible]
def _root_.varve.session.Step.Insts.CoreCmpEq : core.cmp.Eq session.Step := {
  partialEqInst := session.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := session.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [varve::session::{varve::session::Carry}::spent]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.spent : Result session.Carry := do
  let seed ← source.Source.spent
  let keys ← setup.Keyring.new
  let tails ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U16)
  let a := Array.repeat 48#usize 0#u8
  let a1 := Array.repeat 48#usize 0#u8
  ok
    {
      sid := a,
      run := a1,
      seed,
      batch := 0#usize,
      faulty := (alloc.vec.Vec.new Std.U16),
      keys,
      tails
    }

/-- [varve::session::{varve::session::Carry}::sid]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.sid
  (self : session.Carry) : Result (Array Std.U8 48#usize) := do
  ok self.sid

/-- [varve::session::{varve::session::Carry}::run]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.run
  (self : session.Carry) : Result (Array Std.U8 48#usize) := do
  ok self.run

/-- [varve::session::{varve::session::Carry}::seed]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.seed (self : session.Carry) : Result source.Source := do
  ok self.seed

/-- [varve::session::{varve::session::Carry}::batch]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.batch (self : session.Carry) : Result Std.Usize := do
  ok self.batch

/-- [varve::session::{varve::session::Carry}::faulty]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.faulty
  (self : session.Carry) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.faulty)

/-- [varve::session::{varve::session::Carry}::keys]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.keys (self : session.Carry) : Result setup.Keyring := do
  ok self.keys

/-- [varve::session::{varve::session::Carry}::tails]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.impl.tails
  (self : session.Carry) : Result (Slice Std.U16) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) self.tails
  ok (alloc.vec.Vec.deref v)

/-- [varve::session::{varve::session::Carry}::next]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.next
  (self : session.Carry) (faulty : alloc.vec.Vec Std.U16) :
  Result session.Carry
  := do
  let i ← self.batch + 1#usize
  ok { self with batch := i, faulty }

/-- [varve::session::{varve::session::Carry}::take_tails]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.take_tails
  (self : session.Carry) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U16)) × session.Carry)
  := do
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U16)
  let (z1, z2) := core.mem.replace self.tails z
  ok (z1, { self with tails := z2 })

/-- [varve::session::{varve::session::Carry}::spend]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Carry.spend (self : session.Carry) : Result session.Carry := do
  let s ← source.Source.spent
  ok { self with seed := s }

/-- [varve::session::{varve::session::Member}::erase]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.erase (self : session.Member) : Result session.Member := do
  let (s, _) ← lift (alloc.vec.Vec.deref_mut self.shares)
  let _ ← deal.wipe s
  ok { self with shares := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)) }

/-- [varve::session::{impl core::ops::drop::Drop for varve::session::Member}::drop]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.Insts.CoreOpsDropDrop.drop
  (self : session.Member) : Result session.Member := do
  session.Member.erase self

/-- [varve::session::process_seed]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.process_seed
  (identity : setup.Identity) (me : Std.U16) (fresh : Array Std.U8 32#usize)
  (sid : Array Std.U8 48#usize) :
  Result source.Source
  := do
  let i ← lift (UScalar.cast .U8 me)
  let a ← hash.process i identity.secret fresh sid
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  source.Source.new a1 me sid

/-- [varve::session::phase_seed]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.phase_seed
  (seed : source.Source) (me : Std.U16) (sid : Array Std.U8 48#usize) :
  Result source.Source
  := do
  let z ← source.Source.key seed 7#u8 0#u16
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  source.Source.new a me sid

/-- [varve::session::keyring]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.keyring_loop.body
  (members : Slice Std.U16) («at» : Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (keys : setup.Keyring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Keyring)
    setup.Keyring)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let p ← Slice.index_usize posts i
    let o1 ← setup.place members p.sender
    let b := core.option.Option.is_some o1
    if b
    then
      let p1 ← Slice.index_usize posts i
      let «from» ← p1.body.from + «at»
      let i1 ← «from» + wire.VERIFYING
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := «from», «end» := i1 }
      let o2 ← ext.phase_key s
      match o2 with
      | none => ok (cont (iter1, keys))
      | some key =>
        let p2 ← Slice.index_usize posts i
        let keys1 ← setup.Keyring.add keys p2.sender key
        ok (cont (iter1, keys1))
    else ok (cont (iter1, keys))

/-- [varve::session::keyring]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.keyring_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice Std.U16)
  («at» : Std.Usize) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (keys : setup.Keyring) :
  Result setup.Keyring
  := do
  loop
    (fun (iter1, keys1) => session.keyring_loop.body members «at» posts
      incoming iter1 keys1)
    (iter, keys)

/-- [varve::session::keyring]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.keyring
  (members : Slice Std.U16) («at» : Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result setup.Keyring
  := do
  let keys ← setup.Keyring.new
  let i := Slice.len posts
  session.keyring_loop { start := 0#usize, «end» := i } members «at» posts
    incoming keys

/-- [varve::session::posted]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.posted
  (posts : Slice log.Post) (incoming : Slice Std.U8) (me : Std.U16)
  (body : Slice Std.U8) :
  Result Bool
  := do
  let o ← log.by posts me
  match o with
  | none => ok false
  | some i =>
    let p ← Slice.index_usize posts i
    let p1 ← Slice.index_usize posts i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := p.body.from, «end» := p1.body.to }
    wire.same s body

/-- [varve::session::need]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.need
  {T : Type} (value : Option T) : Result (core.result.Result T Abort) := do
  match value with
  | none => ok (core.result.Result.Err Abort.TooFew)
  | some value1 => ok (core.result.Result.Ok value1)

/-- [varve::session::entries_len]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.entries_len
  (setup1 : setup.Setup) (head : table.Head) : Result Std.Usize := do
  let i := alloc.vec.Vec.len head.dealers
  let i1 ← setup.WIDTH * i
  let i2 ← setup.Plan.rows setup1.plan
  let i3 ← i1 * i2
  let i4 ← setup.Plan.rows setup1.plan
  let i5 ← i4 + 1#usize
  let i6 ← setup.Plan.pad_at setup1.plan i5
  let i7 := alloc.vec.Vec.len head.dealers
  let i8 ← i7 - setup1.t
  let i9 ← i6 * i8
  i3 + i9

/-- [varve::session::tag_at]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.tag_at
  (setup1 : setup.Setup) (coin : Slice Std.U16) (pairs : Slice Std.U16)
  (u : Std.Usize) :
  Result (Array Std.U16 21#usize)
  := do
  let pad ← setup.Plan.pad_at setup1.plan u
  let mask ← setup.Plan.mask_at setup1.plan u
  let i ← setup.Plan.pad_len setup1.plan u
  let i1 ← pad + i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U16) pairs { start := pad, «end» := i1 }
  let i2 ← mask + setup.WIDTH
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U16) pairs { start := mask, «end» := i2 }
  table.tag coin s s1

/-- [varve::session::tags]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.tags_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (coin : Slice Std.U16)
  (pairs : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let a1 ←
      session.tag_at
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } coin pairs u
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s
    ok (cont (iter1, out1))

/-- [varve::session::tags]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.tags_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (p : setup.Plan)
  (k : setup.Keyring) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (coin : Slice Std.U16) (pairs : Slice Std.U16) (out : alloc.vec.Vec Std.U16)
  :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => session.tags_loop.body a i i1 i2 p k v coin pairs
      iter1 out1)
    (iter, out)

/-- [varve::session::tags]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.tags
  (setup1 : setup.Setup) (coin : Slice Std.U16) (pairs : Slice Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← setup.Plan.rows setup1.plan
  let i1 ← i + 1#usize
  session.tags_loop { start := 1#usize, «end» := i1 } setup1.sid setup1.n
    setup1.f setup1.t setup1.plan setup1.keys setup1.encapsulation coin pairs
    out

/-- [varve::session::proved]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.proved_loop.body
  (a : Array Std.U8 48#usize) (k : setup.Keyring) (step : Std.U8)
  (root : Array Std.U8 48#usize) (proof : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (last : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k1 =>
    let i ← 1#usize + wire.SIGNATURE
    let «at» ← k1 * i
    let i1 ← Slice.index_usize proof «at»
    let j ← lift (UScalar.cast .U16 i1)
    if j <= last
    then ok (done false)
    else
      let s ← lift (Array.to_slice root)
      let i2 ← «at» + 1#usize
      let i3 ← «at» + 1#usize
      let i4 ← i3 + wire.SIGNATURE
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
          { start := i2, «end» := i4 }
      let b ← log.signed k a step j s s1
      if b
      then ok (cont (iter1, j))
      else ok (done false)

/-- [varve::session::proved]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.proved_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (k : setup.Keyring) (step : Std.U8) (root : Array Std.U8 48#usize)
  (proof : Slice Std.U8) (last : Std.U16) :
  Result Bool
  := do
  loop
    (fun (iter1, last1) => session.proved_loop.body a k step root proof iter1
      last1)
    (iter, last)

/-- [varve::session::proved]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.proved
  (setup1 : setup.Setup) (step : Std.U8) (root : Array Std.U8 48#usize)
  (proof : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len proof
  let i1 ← 1#usize + wire.SIGNATURE
  let i2 ← setup1.t * i1
  if i != i2
  then ok false
  else
    session.proved_loop { start := 0#usize, «end» := setup1.t } setup1.sid
      setup1.keys step root proof 0#u16

/-- [varve::session::certified]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.certified
  (setup1 : setup.Setup) (root : Array Std.U8 48#usize) (proof : Slice Std.U8)
  :
  Result Bool
  := do
  let i ← 1#isize + 9#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  session.proved setup1 i1 root proof

/-- [varve::session::shows]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.shows
  (post : log.Post) (incoming : Slice Std.U8) (root : Array Std.U8 48#usize) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global post.parts
  let sized : Bool ←
    if b
    then
      do
      let i ← post.signature.to - post.signature.from
      ok (i = wire.SIGNATURE)
    else ok false
  if sized
  then
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := post.body.from, «end» := post.body.to }
    let s1 ← lift (Array.to_slice root)
    wire.same s s1
  else ok false

/-- [varve::session::collect]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.collect_loop.body
  (setup1 : setup.Setup) (root : Array Std.U8 48#usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (proof : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (setup.Setup × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (setup1, proof))
  | some i =>
    let p ← Slice.index_usize posts i
    let b ← session.shows p incoming root
    if b
    then
      let i1 := alloc.vec.Vec.len proof
      let i2 ← 1#usize + wire.SIGNATURE
      let i3 ← setup1.t * i2
      if i1 < i3
      then
        let p1 ← Slice.index_usize posts i
        let i4 ← lift (UScalar.cast .U8 p1.sender)
        let proof1 ← alloc.vec.Vec.push proof i4
        let p2 ← Slice.index_usize posts i
        let p3 ← Slice.index_usize posts i
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
            { start := p2.signature.from, «end» := p3.signature.to }
        let proof2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof1 s
        ok (cont (iter1, proof2))
      else ok (cont (iter1, proof))
    else ok (cont (iter1, proof))

/-- [varve::session::collect]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.collect_loop
  (iter : core.ops.range.Range Std.Usize) (setup1 : setup.Setup)
  (root : Array Std.U8 48#usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (proof : alloc.vec.Vec Std.U8) :
  Result (setup.Setup × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, proof1) => session.collect_loop.body setup1 root posts
      incoming iter1 proof1)
    (iter, proof)

/-- [varve::session::collect]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.collect
  (setup1 : setup.Setup) (root : Array Std.U8 48#usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len posts
  let (setup2, proof) ←
    session.collect_loop { start := 0#usize, «end» := i } setup1 root posts
      incoming (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len proof
  let i2 ← 1#usize + wire.SIGNATURE
  let i3 ← setup2.t * i2
  if i1 = i3
  then ok (core.result.Result.Ok proof)
  else ok (core.result.Result.Err Abort.TooFew)

/-- [varve::session::{varve::session::Member}::start]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.start
  (setup1 : setup.Setup) (identity : setup.Identity) (me : Std.U16)
  (fresh : Array Std.U8 32#usize) :
  Result session.Member
  := do
  let seed ← session.process_seed identity me fresh setup1.sid
  let z ← source.Source.key seed 3#u8 0#u16
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let hedge ← source.Source.new a me setup1.sid
  let s ← source.Source.spent
  let k ← setup.Keyring.new
  ok
    {
      me,
      sid := setup1.sid,
      last := none,
      context := setup1.sid,
      seed,
      bound := s,
      hedge,
      join := (alloc.vec.Vec.new Std.U8),
      roster := (alloc.vec.Vec.new Std.U8),
      signer := none,
      keys := k,
      frame := none,
      dealt := none,
      held := (alloc.vec.Vec.new count.Held),
      shares := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
      head := none,
      capsules := (alloc.vec.Vec.new Std.U8),
      files := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
      shown := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
      carry := none,
      table := none
    }

/-- [varve::session::{varve::session::Member}::new]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.new
  (setup1 : setup.Setup) (identity : setup.Identity) (me : Std.U16)
  (fresh : Array Std.U8 32#usize) :
  Result session.Member
  := do
  let _ ← wire.wipe_stack
  session.Member.start setup1 identity me fresh

/-- [varve::session::{varve::session::Member}::at]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.at
  (setup1 : setup.Setup) (identity : setup.Identity) (me : Std.U16)
  (fresh : Array Std.U8 32#usize) :
  Result (Option session.Member)
  := do
  let b ← setup.Setup.lists setup1 identity me
  if b
  then let m ← session.Member.new setup1 identity me fresh
       ok (some m)
  else ok none

/-- [varve::session::{varve::session::Member}::posted]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.posted
  (self : session.Member) :
  Result ((Option session.Step) × (Array Std.U8 48#usize))
  := do
  ok (self.last, self.context)

/-- [varve::session::{varve::session::Member}::erased]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.erased (self : session.Member) : Result Bool := do
  let b := core.option.Option.is_none self.dealt
  let points : Bool ←
    if b
    then
      do
      let b1 ← alloc.vec.Vec.is_empty Global self.held
      if b1
      then alloc.vec.Vec.is_empty Global self.shares
      else ok false
    else ok false
  if points
  then
    let b1 ← source.Source.is_spent self.seed
    if b1
    then
      let b2 ← source.Source.is_spent self.bound
      if b2
      then ok (core.option.Option.is_none self.signer)
      else ok false
    else ok false
  else ok false

/-- [varve::session::{varve::session::Member}::post]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.post
  (self : session.Member) (identity : setup.Identity) (step : session.Step)
  (context : Array Std.U8 48#usize) (body : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let step1 := read_discriminant step
  let i ← lift (IScalar.hcast .U16 step1)
  let rnd ← source.Source.key self.hedge 9#u8 i
  let b ← session.Step.Insts.CoreCmpPartialEqStep.eq step session.Step.Join
  if b
  then
    let step2 := read_discriminant step
    let i1 ← lift (IScalar.hcast .U8 step2)
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) rnd
    let r ← log.seal identity.signing self.me context i1 body parts a
    ok (r, { self with last := (some step), context })
  else
    let b1 ← session.Step.Insts.CoreCmpPartialEqStep.eq step session.Step.Show
    if b1
    then
      let step2 := read_discriminant step
      let i1 ← lift (IScalar.hcast .U8 step2)
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) rnd
      let r ← log.seal identity.signing self.me context i1 body parts a
      ok (r, { self with last := (some step), context })
    else
      match self.signer with
      | none =>
        ok (core.result.Result.Err Abort.Order,
          { self with last := (some step), context })
      | some key =>
        let step2 := read_discriminant step
        let i1 ← lift (IScalar.hcast .U8 step2)
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) rnd
        let r ← log.seal key self.me context i1 body parts a
        ok (r, { self with last := (some step), context })

/-- [varve::session::{varve::session::Member}::posts]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.posts
  (self : session.Member) (setup1 : setup.Setup) (last : session.Step)
  (incoming : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec log.Post) Abort)
  := do
  let b ← session.Step.Insts.CoreCmpPartialEqStep.eq last session.Step.Join
  if b
  then
    let last1 := read_discriminant last
    let i ← lift (IScalar.hcast .U8 last1)
    log.read setup1.n setup1.keys self.context i self.me incoming
  else
    let last1 := read_discriminant last
    let i ← lift (IScalar.hcast .U8 last1)
    log.read setup1.n self.keys self.context i self.me incoming

/-- [varve::session::{varve::session::Member}::helped]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.helped_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (setup1 : setup.Setup)
  (head : table.Head) (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (leaf : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaf)
  | some «at» =>
    let i := alloc.vec.Vec.len head.helpers
    let j ← «at» / i
    let i1 := alloc.vec.Vec.len head.helpers
    let helper ← «at» % i1
    let i2 ← setup.Plan.rows setup1.plan
    let i3 ← j * i2
    let i4 ← i3 + u
    let i5 ← i4 - 1#usize
    let «from» ← setup.WIDTH * i5
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) v1 helper
    let i6 ← «from» + setup.WIDTH
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        v2 { start := «from», «end» := i6 }
    let entry ← alloc.slice.Slice.to_vec core.clone.CloneU16 s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut entry)
    let s2 := alloc.vec.Vec.deref head.coin
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) v «at»
    let s3 := alloc.vec.Vec.deref v3
    let a ← session.tag_at setup1 s2 s3 u
    let s4 ← lift (Array.to_slice a)
    let s5 ← field.sub_assign s1 s4
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) v «at»
    let i7 ← setup.Plan.pad_at setup1.plan u
    let i8 ← u + 1#usize
    let i9 ← setup.Plan.pad_at setup1.plan i8
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        v4 { start := i7, «end» := i9 }
    let leaf1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 leaf s6
    let entry1 := deref_mut_back s5
    let s7 := alloc.vec.Vec.deref entry1
    let leaf2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 leaf1 s7
    ok (cont (iter1, leaf2))

/-- [varve::session::{varve::session::Member}::helped]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.helped_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (setup1 : setup.Setup)
  (head : table.Head) (u : Std.Usize) (leaf : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, leaf1) => session.Member.helped_loop.body v v1 setup1 head u
      iter1 leaf1)
    (iter, leaf)

/-- [varve::session::{varve::session::Member}::helped]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.helped
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head)
  (u : Std.Usize) (leaf : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := alloc.vec.Vec.len self.files
  session.Member.helped_loop { start := 0#usize, «end» := i } self.files
    self.shown setup1 head u leaf

/-- [varve::session::{varve::session::Member}::rows]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.rows_loop.body
  (self : session.Member) (a : Array Std.U8 48#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : table.Head)
  (list : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec table.Row) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    table.Row) × Std.Usize) (Option (alloc.vec.Vec table.Row)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some rows))
  | some u =>
    let i3 ←
      table.Head.own_len head
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } u
    let next ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) list { start := «at», «end» := next }
    let leaf ← alloc.slice.Slice.to_vec core.clone.CloneU16 s
    let leaf1 ←
      session.Member.helped self
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } head u leaf
    let o1 ←
      table.Row.new
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } head u leaf1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let rows1 ← alloc.vec.Vec.push rows val
      ok (cont (iter1, rows1, next))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec table.Row) residual
      ok (done o2)

/-- [varve::session::{varve::session::Member}::rows]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Member)
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : table.Head)
  (list : Slice Std.U16) (rows : alloc.vec.Vec table.Row) («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec table.Row))
  := do
  loop
    (fun (iter1, rows1, at1) => session.Member.rows_loop.body self a i i1 i2 p
      k v head list iter1 rows1 at1)
    (iter, rows, «at»)

/-- [varve::session::{varve::session::Member}::rows]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.rows
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head)
  (list : Slice Std.U16) :
  Result (Option (alloc.vec.Vec table.Row))
  := do
  let i ← setup.Plan.rows setup1.plan
  let i1 ← i + 1#usize
  session.Member.rows_loop { start := 1#usize, «end» := i1 } self setup1.sid
    setup1.n setup1.f setup1.t setup1.plan setup1.keys setup1.encapsulation
    head list (alloc.vec.Vec.new table.Row) 0#usize

/-- [varve::session::{varve::session::Member}::show]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.show
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let o ← core.option.Option.as_ref self.head
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let len ← session.entries_len setup1 val
    let i ← open.columns setup1.f len
    let p ← open.Points.of_bodies posts incoming i
    let o1 ← open.Points.list p setup1.f len
    let r1 ← session.need o1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (o2, o3) := core.option.Option.take self.head
      let r2 ← session.need o2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref val1
        let o4 ← session.Member.rows { self with head := o3 } setup1 val2 s
        let r3 ← session.need o4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (v, v1) ←
            core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
              self.capsules
          let table1 ← table.Table.new val2 v val3
          let root ← table.Table.root table1
          let s1 ← lift (Array.to_slice root)
          let s2 ←
            lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
          session.Member.post
            {
              self
                with
                head := o3,
                capsules := v1,
                files := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
                shown := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
                table := (some table1)
            } identity session.Step.Show setup1.sid s1 s2
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r4, { self with head := o3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, { self with head := o3 })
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

/-- [varve::session::{varve::session::Member}::gather]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.gather
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let o ← core.option.Option.as_ref self.head
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val.missing
    if b
    then
      let i ← session.entries_len setup1 val
      let width ← open.columns setup1.f i
      let p ← open.Points.of_parts posts incoming width
      let i1 ← 2#usize * setup1.f
      let i2 ← i1 + 1#usize
      let o1 ← open.Points.open p setup1.f i2
      let body ←
        match o1 with
        | none => ok (alloc.vec.Vec.new Std.U8)
        | some values => let s := alloc.vec.Vec.deref values
                         open.packed s
      let s := alloc.vec.Vec.deref body
      let s1 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      let (reply, self1) ←
        session.Member.post self identity session.Step.Gather self.context s s1
      ok (reply, { self1 with signer := none })
    else
      let i ← setup.Plan.rows setup1.plan
      let i1 ← setup.WIDTH * i
      let i2 := alloc.vec.Vec.len val.missing
      let len ← i1 * i2
      let p ← open.Points.of_bodies posts incoming len
      let s := alloc.vec.Vec.deref val.helpers
      let o1 ← open.Points.show p setup1.f s
      let r1 ← session.need o1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i3 ← session.entries_len setup1 val
        let width ← open.columns setup1.f i3
        let p1 ← open.Points.of_parts posts incoming width
        let i4 ← 2#usize * setup1.f
        let i5 ← i4 + 1#usize
        let o2 ← open.Points.open p1 setup1.f i5
        let body ←
          match o2 with
          | none => ok (alloc.vec.Vec.new Std.U8)
          | some values => let s1 := alloc.vec.Vec.deref values
                           open.packed s1
        let s1 := alloc.vec.Vec.deref body
        let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let (reply, self1) ←
          session.Member.post { self with shown := val1 } identity
            session.Step.Gather self.context s1 s2
        ok (reply, { self1 with signer := none })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let reply ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (reply, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reply ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (reply, self)

/-- [varve::session::{varve::session::Member}::column]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.column
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head)
  (j : Std.U16) (len : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U16)
      head.dealers { «end» := setup1.t }
  let s1 := alloc.vec.Vec.deref self.shares
  let v ← field.through s s1 len j
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v

/-- [varve::session::{varve::session::Member}::missing_tags]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.missing_tags_loop.body
  (self : session.Member) (setup1 : setup.Setup) (a : Array Std.U8 48#usize)
  (a1 : Array Std.U8 48#usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec Std.U16) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (a2 : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize) (shown : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 k
    let i1 ← setup.Plan.pairs_len setup1.plan
    let column ←
      session.Member.column self setup1
        {
          sid := a,
          run := a1,
          dealers := v,
          missing := v1,
          helpers := v2,
          coin := v3,
          capsules := a2
        } i i1
    let s := alloc.vec.Vec.deref v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) column
    let s1 := alloc.vec.Vec.deref v4
    let shown1 ← session.tags setup1 s s1 shown
    ok (cont (iter1, shown1))

/-- [varve::session::{varve::session::Member}::missing_tags]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.missing_tags_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Member)
  (setup1 : setup.Setup) (a : Array Std.U8 48#usize)
  (a1 : Array Std.U8 48#usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec Std.U16) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (a2 : Array Std.U8 48#usize)
  (shown : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, shown1) => session.Member.missing_tags_loop.body self setup1 a
      a1 v v1 v2 v3 a2 iter1 shown1)
    (iter, shown)

/-- [varve::session::{varve::session::Member}::missing_tags]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.missing_tags
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := alloc.vec.Vec.len head.missing
  session.Member.missing_tags_loop { start := 0#usize, «end» := i } self setup1
    head.sid head.run head.dealers head.missing head.helpers head.coin
    head.capsules (alloc.vec.Vec.new Std.U16)

/-- [varve::session::{varve::session::Member}::entries_at]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.entries_at_loop0.body
  (self : session.Member) (setup1 : setup.Setup) (v : alloc.vec.Vec Std.U16)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some k =>
    let s := alloc.vec.Vec.deref v
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) self.shares k
    let s1 := alloc.vec.Vec.deref v1
    let a ← session.tag_at setup1 s s1 u
    let s2 ← lift (Array.to_slice a)
    let list1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 list s2
    ok (cont (iter1, list1))

/-- [varve::session::{varve::session::Member}::entries_at]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.entries_at_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Member)
  (setup1 : setup.Setup) (v : alloc.vec.Vec Std.U16) (u : Std.Usize)
  (list : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, list1) => session.Member.entries_at_loop0.body self setup1 v u
      iter1 list1)
    (iter, list)

/-- [varve::session::{varve::session::Member}::entries_at]: loop body 1:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.entries_at_loop1.body
  (setup1 : setup.Setup)
  (offsets : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some k =>
    let z ← Slice.index_usize offsets k
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← setup.Plan.pad_at setup1.plan u
    let i1 ← u + 1#usize
    let i2 ← setup.Plan.pad_at setup1.plan i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        v { start := i, «end» := i2 }
    let list1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 list s
    ok (cont (iter1, list1))

/-- [varve::session::{varve::session::Member}::entries_at]: loop 1:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.entries_at_loop1
  (iter : core.ops.range.Range Std.Usize) (setup1 : setup.Setup)
  (offsets : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) (u : Std.Usize)
  (list : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, list1) => session.Member.entries_at_loop1.body setup1 offsets
      u iter1 list1)
    (iter, list)

/-- [varve::session::{varve::session::Member}::entries_at]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.entries_at
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head)
  (offsets : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) (u : Std.Usize)
  (list : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := alloc.vec.Vec.len head.dealers
  let list1 ←
    session.Member.entries_at_loop0 { start := 0#usize, «end» := i } self
      setup1 head.coin u list
  let i1 := Slice.len offsets
  session.Member.entries_at_loop1 { start := 0#usize, «end» := i1 } setup1
    offsets u list1

/-- [varve::session::{varve::session::Member}::offsets]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.offsets_loop.body
  (self : session.Member) (a : Array Std.U8 48#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 48#usize)
  (a2 : Array Std.U8 48#usize) (v1 : alloc.vec.Vec Std.U16)
  (v2 : alloc.vec.Vec Std.U16) (v3 : alloc.vec.Vec Std.U16)
  (v4 : alloc.vec.Vec Std.U16) (a3 : Array Std.U8 48#usize) (pads : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (offsets : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done offsets)
  | some k1 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 k1
    let column ←
      session.Member.column self
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        }
        {
          sid := a1,
          run := a2,
          dealers := v1,
          missing := v2,
          helpers := v3,
          coin := v4,
          capsules := a3
        } i3 pads
    let (v5, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) column
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) self.shares k1
    let s1 := alloc.vec.Vec.deref v6
    let s2 ← field.sub_assign s s1
    let v7 := deref_mut_back1 s2
    let column1 := deref_mut_back v7
    let offsets1 ← alloc.vec.Vec.push offsets column1
    ok (cont (iter1, offsets1))

/-- [varve::session::{varve::session::Member}::offsets]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.offsets_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Member)
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 48#usize)
  (a2 : Array Std.U8 48#usize) (v1 : alloc.vec.Vec Std.U16)
  (v2 : alloc.vec.Vec Std.U16) (v3 : alloc.vec.Vec Std.U16)
  (v4 : alloc.vec.Vec Std.U16) (a3 : Array Std.U8 48#usize) (pads : Std.Usize)
  (offsets : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, offsets1) => session.Member.offsets_loop.body self a i i1 i2 p
      k v a1 a2 v1 v2 v3 v4 a3 pads iter1 offsets1)
    (iter, offsets)

/-- [varve::session::{varve::session::Member}::offsets]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.offsets
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  let i ← setup.Plan.rows setup1.plan
  let i1 ← i + 1#usize
  let pads ← setup.Plan.pad_at setup1.plan i1
  let i2 := alloc.vec.Vec.len head.dealers
  session.Member.offsets_loop { start := setup1.t, «end» := i2 } self
    setup1.sid setup1.n setup1.f setup1.t setup1.plan setup1.keys
    setup1.encapsulation head.sid head.run head.dealers head.missing
    head.helpers head.coin head.capsules pads (alloc.vec.Vec.new
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))

/-- [varve::session::{varve::session::Member}::entries]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.entries_loop.body
  (self : session.Member) (a : Array Std.U8 48#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : table.Head)
  (offsets : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some u =>
    let s := alloc.vec.Vec.deref offsets
    let list1 ←
      session.Member.entries_at self
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } head s u list
    ok (cont (iter1, list1))

/-- [varve::session::{varve::session::Member}::entries]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.entries_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Member)
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : table.Head)
  (offsets : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (list : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, list1) => session.Member.entries_loop.body self a i i1 i2 p k
      v head offsets iter1 list1)
    (iter, list)

/-- [varve::session::{varve::session::Member}::entries]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.entries
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  let offsets ← session.Member.offsets self setup1 head
  let i ← session.entries_len setup1 head
  let list := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← setup.Plan.rows setup1.plan
  let i2 ← i1 + 1#usize
  let list1 ←
    session.Member.entries_loop { start := 1#usize, «end» := i2 } self
      setup1.sid setup1.n setup1.f setup1.t setup1.plan setup1.keys
      setup1.encapsulation head offsets list
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) list1

/-- [varve::session::{varve::session::Member}::spread]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.spread
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let i ← setup.COIN
  let p ← open.Points.of_bodies posts incoming i
  let i1 ← 2#usize * setup1.f
  let i2 ← i1 + 1#usize
  let o ← open.Points.open p setup1.f i2
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o1, o2) := core.option.Option.take self.head
    let r1 ← session.need o1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← alloc.vec.Vec.is_empty Global self.shares
      if b
      then
        let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
        let s1 :=
          alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        let (reply, self1) ←
          session.Member.post
            { self with head := (some { val1 with coin := val }) } identity
            session.Step.Spread self.context s s1
        let self2 ← session.Member.erase self1
        let s2 ← source.Source.spent
        let s3 ← source.Source.spent
        ok (reply, { self2 with seed := s2, bound := s3 })
      else
        let o3 ← core.option.Option.as_ref self.frame
        let r2 ← session.need o3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s := alloc.vec.Vec.deref val2.members
          let z ←
            session.Member.entries { self with head := o2 } setup1
              { val1 with coin := val }
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U16.Insts.ZeroizeDefaultIsZeroes)) z
          let s1 := alloc.vec.Vec.deref v
          let parts ← open.spread setup1.n setup1.f s s1
          let v1 ←
            session.Member.missing_tags { self with head := o2 } setup1
              { val1 with coin := val }
          let s2 := alloc.vec.Vec.deref v1
          let body ← open.packed s2
          let s3 := alloc.vec.Vec.deref body
          let s4 := alloc.vec.Vec.deref parts
          let (reply, self1) ←
            session.Member.post
              { self with head := (some { val1 with coin := val }) } identity
              session.Step.Spread self.context s3 s4
          let self2 ← session.Member.erase self1
          let s5 ← source.Source.spent
          let s6 ← source.Source.spent
          ok (reply, { self2 with seed := s5, bound := s6 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let reply ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (reply, { self with head := o2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let reply ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (reply, { self with head := o2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reply ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (reply, self)

/-- [varve::session::{varve::session::Member}::tails]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.tails_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool)
  (column : zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  (iter : core.ops.range.Range Std.Usize) (tails : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tails)
  | some rank =>
    let i5 ←
      setup.Plan.keyed
        {
          views := i,
          spare := i1,
          first := i2,
          every := i3,
          count := i4,
          timely := b
        } rank
    let i6 ←
      setup.Plan.pad_at
        {
          views := i,
          spare := i1,
          first := i2,
          every := i3,
          count := i4,
          timely := b
        } i5
    let «from» ← i6 + setup.WIDTH
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) column
    let i7 ← «from» + setup.TAIL
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        v { start := «from», «end» := i7 }
    let tails1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 tails s
    ok (cont (iter1, tails1))

/-- [varve::session::{varve::session::Member}::tails]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.tails_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (column : zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  (tails : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, tails1) => session.Member.tails_loop.body i i1 i2 i3 i4 b
      column iter1 tails1)
    (iter, tails)

/-- [varve::session::{varve::session::Member}::tails]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.tails
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  let i ← setup.Plan.rows setup1.plan
  let i1 ← i + 1#usize
  let i2 ← setup.Plan.pad_at setup1.plan i1
  let column ← session.Member.column self setup1 head 0#u16 i2
  let i3 ← setup.TAIL * setup1.plan.count
  let tails := alloc.vec.Vec.with_capacity Std.U16 i3
  let tails1 ←
    session.Member.tails_loop { start := 0#usize, «end» := setup1.plan.count }
      setup1.plan.views setup1.plan.spare setup1.plan.first setup1.plan.every
      setup1.plan.count setup1.plan.timely column tails
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) tails1

/-- [varve::session::{varve::session::Member}::keep_tails]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.keep_tails
  (self : session.Member) (setup1 : setup.Setup) :
  Result ((core.result.Result Unit Abort) × session.Member)
  := do
  let o ← core.option.Option.as_ref self.head
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let tails ← session.Member.tails self setup1 val
    let (o1, o2) := core.option.Option.take self.carry
    match o1 with
    | none => ok (core.result.Result.Ok (), { self with carry := o2 })
    | some carry =>
      ok (core.result.Result.Ok (),
        { self with carry := (some { carry with tails }) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [varve::session::{varve::session::Member}::coin]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.coin
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i ← log.count posts incoming s
  if i < setup1.t
  then ok (core.result.Result.Err Abort.TooFew, self)
  else
    let b ← alloc.vec.Vec.is_empty Global self.shares
    if b
    then
      let s1 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
      let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      session.Member.post self identity session.Step.Coin self.context s1 s2
    else
      let i1 := alloc.vec.Vec.len self.shares
      let ones ← alloc.vec.from_elem core.clone.CloneU16 1#u16 i1
      let i2 := alloc.vec.Vec.len self.shares
      let all ← field.first i2
      let s1 := alloc.vec.Vec.deref ones
      let s2 := alloc.vec.Vec.deref self.shares
      let s3 := alloc.vec.Vec.deref all
      let i3 ← setup.Plan.pairs_len setup1.plan
      let i4 ← setup.COIN
      let v ← field.combine s1 s2 s3 i3 i4
      let s4 := alloc.vec.Vec.deref v
      let body ← open.packed s4
      let (r, self1) ← session.Member.keep_tails self setup1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s5 := alloc.vec.Vec.deref body
        let s6 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        session.Member.post self1 identity session.Step.Coin self1.context s5
          s6
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1, self1)

/-- [varve::session::by_missing]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.by_missing_loop.body
  (helpers : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (files : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U16))) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U16))) (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i ← «at» % helpers
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.U16))) files i
    let i1 ← «at» / helpers
    let (v1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U16)) v i1
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U16) v1
    let out1 ← alloc.vec.Vec.push out v2
    let v4 := index_mut_back1 v3
    let files1 := index_mut_back v4
    ok (cont (iter1, files1, out1))

/-- [varve::session::by_missing]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.by_missing_loop
  (iter : core.ops.range.Range Std.Usize)
  (files : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (helpers : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, files1, out1) => session.by_missing_loop.body helpers iter1
      files1 out1)
    (iter, files, out)

/-- [varve::session::by_missing]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.by_missing
  (files : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (missing : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  let helpers := alloc.vec.Vec.len files
  let i ← missing * helpers
  session.by_missing_loop { start := 0#usize, «end» := i } files helpers
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))

/-- [varve::session::capsules_of]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.capsules_of_loop.body
  (chosen : Slice Std.Usize) (posts : Slice log.Post) (incoming : Slice Std.U8)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i := Slice.len chosen
    let i1 ← «at» % i
    let i2 ← Slice.index_usize chosen i1
    let p ← Slice.index_usize posts i2
    let i3 := Slice.len chosen
    let i4 ← «at» / i3
    let i5 ← each * i4
    let «from» ← p.body.from + i5
    let i6 ← «from» + wire.CAPSULE
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := «from», «end» := i6 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [varve::session::capsules_of]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.capsules_of_loop
  (iter : core.ops.range.Range Std.Usize) (chosen : Slice Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8) (each : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.capsules_of_loop.body chosen posts incoming
      each iter1 out1)
    (iter, out)

/-- [varve::session::capsules_of]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.capsules_of
  (setup1 : setup.Setup) (missing : Std.Usize) (chosen : Slice Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← setup.Plan.pairs_len setup1.plan
  let i1 ← field.packed_len i
  let each ← wire.CAPSULE + i1
  let i2 := Slice.len chosen
  let i3 ← missing * i2
  session.capsules_of_loop { start := 0#usize, «end» := i3 } chosen posts
    incoming each (alloc.vec.Vec.new Std.U8)

/-- [varve::session::makers]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.makers_loop.body
  (chosen : Slice Std.Usize) (posts : Slice log.Post)
  (iter : core.ops.range.Range Std.Usize) (senders : alloc.vec.Vec Std.U16)
  (ids : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U16) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (senders, ids))
  | some k =>
    let i ← Slice.index_usize chosen k
    let p ← Slice.index_usize posts i
    let senders1 ← alloc.vec.Vec.push senders p.sender
    let i1 ← Slice.index_usize chosen k
    let p1 ← Slice.index_usize posts i1
    let s ← lift (Array.to_slice p1.id)
    let ids1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ids s
    ok (cont (iter1, senders1, ids1))

/-- [varve::session::makers]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.makers_loop
  (iter : core.ops.range.Range Std.Usize) (chosen : Slice Std.Usize)
  (posts : Slice log.Post) (senders : alloc.vec.Vec Std.U16)
  (ids : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, senders1, ids1) => session.makers_loop.body chosen posts iter1
      senders1 ids1)
    (iter, senders, ids)

/-- [varve::session::makers]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.makers
  (chosen : Slice Std.Usize) (posts : Slice log.Post) :
  Result ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len chosen
  session.makers_loop { start := 0#usize, «end» := i } chosen posts
    (alloc.vec.Vec.new Std.U16) (alloc.vec.Vec.new Std.U8)

/-- [varve::session::read_file]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.read_file_loop.body
  (body : Slice Std.U8) (len : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some j =>
    let i ← each * j
    let i1 ← i + wire.CAPSULE
    let i2 ← j + 1#usize
    let i3 ← each * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i1, «end» := i3 }
    let o1 ← field.unpack s len
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U16)) residual
      ok (done o2)

/-- [varve::session::read_file]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.read_file_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (len : Std.Usize) (each : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, out1) => session.read_file_loop.body body len each iter1 out1)
    (iter, out)

/-- [varve::session::read_file]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.read_file
  (setup1 : setup.Setup) (missing : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let len ← setup.Plan.pairs_len setup1.plan
  let i ← field.packed_len len
  let each ← wire.CAPSULE + i
  let i1 := Slice.len body
  let i2 ← each * missing
  if i1 != i2
  then ok none
  else
    session.read_file_loop { start := 0#usize, «end» := missing } body len each
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))

/-- [varve::session::plain]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.plain
  (members : Slice Std.U16) (post : log.Post) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global post.parts
  if b
  then
    let o ← setup.place members post.sender
    ok (core.option.Option.is_some o)
  else ok false

/-- [varve::session::whole_files]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.whole_files_loop.body
  (setup1 : setup.Setup) (members : Slice Std.U16) (missing : Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (chosen : alloc.vec.Vec Std.Usize)
  (files : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U16)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (chosen, files))
  | some i =>
    let p ← Slice.index_usize posts i
    let p1 ← Slice.index_usize posts i
    let plain ← session.plain members p1
    let i1 := alloc.vec.Vec.len files
    let i2 ← 2#usize * setup1.f
    let i3 ← i2 + 1#usize
    if i1 < i3
    then
      if plain
      then
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
            { start := p.body.from, «end» := p.body.to }
        let o1 ← session.read_file setup1 missing s
        match o1 with
        | none => ok (cont (iter1, chosen, files))
        | some file =>
          let chosen1 ← alloc.vec.Vec.push chosen i
          let files1 ← alloc.vec.Vec.push files file
          ok (cont (iter1, chosen1, files1))
      else ok (cont (iter1, chosen, files))
    else ok (cont (iter1, chosen, files))

/-- [varve::session::whole_files]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.whole_files_loop
  (iter : core.ops.range.Range Std.Usize) (setup1 : setup.Setup)
  (members : Slice Std.U16) (missing : Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (chosen : alloc.vec.Vec Std.Usize)
  (files : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U16))) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))))
  := do
  loop
    (fun (iter1, chosen1, files1) => session.whole_files_loop.body setup1
      members missing posts incoming iter1 chosen1 files1)
    (iter, chosen, files)

/-- [varve::session::whole_files]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.whole_files
  (setup1 : setup.Setup) (members : Slice Std.U16) (missing : Std.Usize)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))))
  := do
  let i := Slice.len posts
  session.whole_files_loop { start := 0#usize, «end» := i } setup1 members
    missing posts incoming (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new
    (alloc.vec.Vec (alloc.vec.Vec Std.U16)))

/-- [varve::session::{varve::session::Member}::echo]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.echo
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let o ← core.option.Option.as_ref self.head
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let missing := alloc.vec.Vec.len val.missing
    let o1 ← core.option.Option.as_ref self.frame
    let r1 ← session.need o1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1.members
      let (chosen, files) ← session.whole_files setup1 s missing posts incoming
      let i := alloc.vec.Vec.len files
      let i1 ← 2#usize * setup1.f
      let i2 ← i1 + 1#usize
      if i < i2
      then ok (core.result.Result.Err Abort.TooFew, self)
      else
        let (o2, o3) := core.option.Option.take self.head
        let r2 ← session.need o2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s1 := alloc.vec.Vec.deref chosen
          let v ← session.capsules_of setup1 missing s1 posts incoming
          let v1 ← session.by_missing files missing
          let s2 := alloc.vec.Vec.deref chosen
          let (helpers, listed) ← session.makers s2 posts
          let s3 := alloc.vec.Vec.deref helpers
          let a ← setup.set_bytes s3
          let s4 ← lift (Array.to_slice a)
          let listed1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed s4
          let s5 := alloc.vec.Vec.deref v
          let a1 ← table.capsules_digest s5
          let s6 := alloc.vec.Vec.deref listed1
          let a2 ← hash.listed self.context s6
          let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let s8 ←
            lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
          session.Member.post
            {
              self
                with
                head := (some { val2 with helpers, capsules := a1 }),
                capsules := v,
                files := v1
            } identity session.Step.Echo a2 s7 s8
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r3, { self with head := o3 })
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

/-- [varve::session::points_of]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.points_of_loop.body
  (iter : core.ops.range.Range Std.Usize) (counted : Slice count.Held)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice count.Held) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U16))) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U16)) × (Slice count.Held)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, counted))
  | some k =>
    let (h, index_mut_back) ← Slice.index_mut_usize counted k
    let (o1, o2) := core.option.Option.take h.shares
    match o1 with
    | none =>
      let s := index_mut_back { h with shares := o2 }
      ok (cont (iter1, s, points))
    | some shares =>
      let (z, _) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) shares 0#usize
      let (v, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) z
      let (v1, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U16) v
      let points1 ← alloc.vec.Vec.push points v1
      let s := index_mut_back { h with shares := o2 }
      ok (cont (iter1, s, points1))

/-- [varve::session::points_of]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.points_of_loop
  (iter : core.ops.range.Range Std.Usize) (counted : Slice count.Held)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U16)) × (Slice count.Held))
  := do
  loop
    (fun (iter1, counted1, points1) => session.points_of_loop.body iter1
      counted1 points1)
    (iter, counted, points)

/-- [varve::session::points_of]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.points_of
  (counted : Slice count.Held) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U16)) × (Slice count.Held))
  := do
  let i := Slice.len counted
  session.points_of_loop { start := 0#usize, «end» := i } counted
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))

/-- [varve::session::dealers_of]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.dealers_of_loop.body
  (counted : Slice count.Held) (iter : core.ops.range.Range Std.Usize)
  (dealers : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dealers)
  | some k =>
    let h ← Slice.index_usize counted k
    let dealers1 ← alloc.vec.Vec.push dealers h.dealer
    ok (cont (iter1, dealers1))

/-- [varve::session::dealers_of]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.dealers_of_loop
  (iter : core.ops.range.Range Std.Usize) (counted : Slice count.Held)
  (dealers : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, dealers1) => session.dealers_of_loop.body counted iter1
      dealers1)
    (iter, dealers)

/-- [varve::session::dealers_of]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.dealers_of
  (counted : Slice count.Held) : Result (alloc.vec.Vec Std.U16) := do
  let i := Slice.len counted
  session.dealers_of_loop { start := 0#usize, «end» := i } counted
    (alloc.vec.Vec.new Std.U16)

/-- [varve::session::{varve::session::Member}::help]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.help
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head)
  (j : Std.U16) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let coins ← source.Source.key self.bound 5#u8 j
  let i ← lift (UScalar.cast .Usize j)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) setup1.encapsulation i1
  let s := alloc.vec.Vec.deref v
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let o ← ext.encapsulate s a
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (out, key) := val
    let i2 ← setup.Plan.pairs_len setup1.plan
    let column ← session.Member.column self setup1 head j i2
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) column
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let z ← table.pairs setup1 head.run j self.me a1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← field.sub_assign s1 s2
    let v3 := deref_mut_back1 s3
    let column1 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) column1
    let s4 := alloc.vec.Vec.deref v4
    let out1 ← field.pack s4 out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [varve::session::{varve::session::Member}::help_all]: loop body 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop_body]
def _root_.varve.session.Member.help_all_loop.body
  (self : session.Member) (setup1 : setup.Setup) (a : Array Std.U8 48#usize)
  (a1 : Array Std.U8 48#usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec Std.U16) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (a2 : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok body))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 k
    let r ←
      session.Member.help self setup1
        {
          sid := a,
          run := a1,
          dealers := v,
          missing := v1,
          helpers := v2,
          coin := v3,
          capsules := a2
        } i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
      ok (cont (iter1, body1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [varve::session::{varve::session::Member}::help_all]: loop 0:
    Source: 'varve/src/session.rs' -/
@[rust_loop]
def _root_.varve.session.Member.help_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Member)
  (setup1 : setup.Setup) (a : Array Std.U8 48#usize)
  (a1 : Array Std.U8 48#usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec Std.U16) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (a2 : Array Std.U8 48#usize)
  (body : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, body1) => session.Member.help_all_loop.body self setup1 a a1 v
      v1 v2 v3 a2 iter1 body1)
    (iter, body)

/-- [varve::session::{varve::session::Member}::help_all]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.help_all
  (self : session.Member) (setup1 : setup.Setup) (head : table.Head) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := alloc.vec.Vec.len head.missing
  session.Member.help_all_loop { start := 0#usize, «end» := i } self setup1
    head.sid head.run head.dealers head.missing head.helpers head.coin
    head.capsules (alloc.vec.Vec.new Std.U8)

/-- [varve::session::{varve::session::Member}::file]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.file
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault count.Held) self.held
  let counted ← count.counted v setup1.t
  let i := alloc.vec.Vec.len counted
  if i < setup1.t
  then
    ok (core.result.Result.Err Abort.TooFew,
      { self with dealt := none, held := v1 })
  else
    let s := alloc.vec.Vec.deref counted
    let context ← count.digest self.context s
    let s1 := alloc.vec.Vec.deref counted
    let dealers ← session.dealers_of s1
    let (s2, _) ← lift (alloc.vec.Vec.deref_mut counted)
    let (v2, _) ← session.points_of s2
    let i1 := alloc.vec.Vec.len v2
    let i2 := alloc.vec.Vec.len dealers
    let self1 ←
      if i1 < i2
      then
        session.Member.erase
          { self with dealt := none, held := v1, shares := v2 }
      else ok { self with dealt := none, held := v1, shares := v2 }
    let s3 := alloc.vec.Vec.deref dealers
    let missing ← setup.others setup1.n s3
    let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let capsules ← table.capsules_digest s4
    let b ← alloc.vec.Vec.is_empty Global missing
    if b
    then
      let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s6 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      session.Member.post
        {
          self1
            with
            head :=
              (some
                {
                  sid := setup1.sid,
                  run := self1.context,
                  dealers,
                  missing,
                  helpers := (alloc.vec.Vec.new Std.U16),
                  coin := (alloc.vec.Vec.new Std.U16),
                  capsules
                })
        } identity session.Step.Echo context s5 s6
    else
      let b1 ← alloc.vec.Vec.is_empty Global self1.shares
      if b1
      then
        let s5 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
        let s6 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        session.Member.post
          {
            self1
              with
              head :=
                (some
                  {
                    sid := setup1.sid,
                    run := self1.context,
                    dealers,
                    missing,
                    helpers := (alloc.vec.Vec.new Std.U16),
                    coin := (alloc.vec.Vec.new Std.U16),
                    capsules
                  })
          } identity session.Step.File context s5 s6
      else
        let r ←
          session.Member.help_all self1 setup1
            {
              sid := setup1.sid,
              run := self1.context,
              dealers,
              missing,
              helpers := (alloc.vec.Vec.new Std.U16),
              coin := (alloc.vec.Vec.new Std.U16),
              capsules
            }
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s5 := alloc.vec.Vec.deref val
          let s6 ←
            lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
          session.Member.post
            {
              self1
                with
                head :=
                  (some
                    {
                      sid := setup1.sid,
                      run := self1.context,
                      dealers,
                      missing,
                      helpers := (alloc.vec.Vec.new Std.U16),
                      coin := (alloc.vec.Vec.new Std.U16),
                      capsules
                    })
            } identity session.Step.File context s5 s6
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r1, self1)

/-- [varve::session::{varve::session::Member}::settle]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.settle
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let o ← core.option.Option.as_ref self.frame
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.held)
    let s1 ← count.settle val s posts incoming
    let v := deref_mut_back s1
    session.Member.file { self with held := v } setup1 identity
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [varve::session::{varve::session::Member}::answer]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.answer
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let o ← core.option.Option.as_ref self.frame
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.held)
    let (b, s1) ← count.tally val s posts incoming
    if b
    then
      let v := deref_mut_back s1
      let s2 := alloc.vec.Vec.deref v
      let o1 ← core.option.Option.as_ref self.dealt
      let r1 ← session.need o1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let body ← count.answer setup1.f self.me s2 val1 self.bound
        let s3 := alloc.vec.Vec.deref body
        let s4 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        session.Member.post { self with held := v } identity
          session.Step.Answer self.context s3 s4
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, { self with held := v })
    else
      let v := deref_mut_back s1
      session.Member.file { self with held := v } setup1 identity
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [varve::session::{varve::session::Member}::state]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.state
  (self : session.Member) (identity : setup.Identity) (posts : Slice log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let (o, o1) := core.option.Option.take self.dealt
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (own, v) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (zeroize.Zeroizing
        (alloc.vec.Vec Std.U16))) val.own
    let z ← count.kem_seed self.seed
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let dk ← ext.kem_expanded a
    let o2 ← core.option.Option.as_ref self.frame
    let r1 ← session.need o2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) dk
      let s := alloc.vec.Vec.deref v1
      let (held, statement) ← count.receive val1 self.me s own posts incoming
      let s1 := alloc.vec.Vec.deref statement
      let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      session.Member.post
        { self with dealt := (some { val with own := v }), held } identity
        session.Step.State self.context s1 s2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, { self with dealt := (some { val with own := v }) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with dealt := o1 })

/-- [varve::session::{varve::session::Member}::deal]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.deal
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (posts : Slice log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let phases ← if setup1.plan.count > 0#usize
               then ok 2#usize
               else ok 1#usize
  let i ← phases * wire.VERIFYING
  let frame ← count.frame setup1.n setup1.sid i posts incoming
  let i1 := alloc.vec.Vec.len frame.members
  if i1 < setup1.t
  then ok (core.result.Result.Err Abort.TooFew, self)
  else
    let s := alloc.vec.Vec.deref self.join
    let b ← session.posted posts incoming self.me s
    if b
    then
      let i2 ← setup.Plan.pairs_len setup1.plan
      let i3 ← setup.COIN
      let i4 ← i2 + i3
      let v ←
        alloc.vec.Vec.push frame.sharings
          ({ degree := setup1.f, len := i4, zero := false } : deal.Sharing)
      let s1 := alloc.vec.Vec.deref frame.members
      let k ← session.keyring s1 wire.CAPSULE posts incoming
      let (o, b1) ←
        if phases = 2#usize
        then
          do
          let s2 := alloc.vec.Vec.deref frame.members
          let i5 ← wire.CAPSULE + wire.VERIFYING
          let keys ← session.keyring s2 i5 posts incoming
          let seed ← session.phase_seed self.seed self.me setup1.sid
          let (b2, faulty) ←
            if setup1.plan.timely
            then
              do
              let s3 := alloc.vec.Vec.deref frame.members
              let faulty1 ← setup.others setup1.n s3
              ok (true, faulty1)
            else ok (false, alloc.vec.Vec.new Std.U16)
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U16)
          ok (some
            ({
               sid := setup1.sid,
               run := frame.run,
               seed,
               batch := 1#usize,
               faulty,
               keys,
               tails := z
             } : session.Carry), b2)
        else ok (self.carry, setup1.plan.timely)
      let i5 ← phases * wire.VERIFYING
      let v1 ← count.joins i5 posts incoming
      let s2 ← source.Source.under self.seed frame.run
      let i6 ← setup.Plan.pairs_len { setup1.plan with timely := b1 }
      let i7 ← setup.COIN
      let i8 ← i6 + i7
      let v2 := alloc.vec.Vec.with_capacity Std.U16 i8
      let values ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v2
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) values
      let z ←
        table.pairs { setup1 with plan := { setup1.plan with timely := b1 } }
          frame.run self.me 0#u16 identity.own
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) z
      let s3 := alloc.vec.Vec.deref v4
      let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 v3 s3
      let values1 := deref_mut_back v5
      let (v6, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) values1
      let i9 ← setup.COIN
      let z1 ← source.Source.values s2 4#u8 0#u16 i9
      let v7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U16.Insts.ZeroizeDefaultIsZeroes)) z1
      let s4 := alloc.vec.Vec.deref v7
      let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 v6 s4
      let values2 := deref_mut_back1 v8
      let s5 ← lift (Array.to_slice (Array.make 1#usize [ values2 ]))
      let o1 ← deal.Frame.deal { frame with sharings := v } self.me s5 s2
      let r ← session.need o1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s6 := alloc.vec.Vec.deref val.body
        let s7 := alloc.vec.Vec.deref val.parts
        let (reply, self1) ←
          session.Member.post
            { self with bound := s2, roster := v1, keys := k, carry := o }
            identity session.Step.Deal frame.run s6 s7
        ok (reply,
          {
            self1
              with
              frame := (some { frame with sharings := v }), dealt := (some val)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let reply ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (reply,
          { self with bound := s2, roster := v1, keys := k, carry := o })
    else ok (core.result.Result.Err Abort.Order, self)

/-- [varve::session::{varve::session::Member}::join]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.impl.join
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let z ← count.kem_seed self.seed
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let body ← ext.kem_key a
  let o ← count.signer self.seed
  let r ← session.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (signer, key) := val
    let s := alloc.vec.Vec.deref key
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    if setup1.plan.count > 0#usize
    then
      let s1 ← session.phase_seed self.seed self.me setup1.sid
      let o1 ← count.signer s1
      let r1 ← session.need o1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (_, v) := val1
        let s2 := alloc.vec.Vec.deref v
        let body2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s2
        let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 body2
        let s3 := alloc.vec.Vec.deref body2
        let s4 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        session.Member.post { self with join := v1, signer := (some signer) }
          identity session.Step.Join setup1.sid s3 s4
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, { self with signer := (some signer) })
    else
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 body1
      let s1 := alloc.vec.Vec.deref body1
      let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      session.Member.post { self with join := v, signer := (some signer) }
        identity session.Step.Join setup1.sid s1 s2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [varve::session::{varve::session::Member}::step]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.step
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let s ← lift (Array.to_slice self.sid)
  let s1 ← lift (Array.to_slice setup1.sid)
  let b ← wire.same s s1
  if b
  then
    match self.last with
    | none => session.Member.impl.join self setup1 identity
    | some last =>
      let r ← session.Member.posts self setup1 last incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match last with
        | session.Step.Join =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.deal self setup1 identity s2 incoming
        | session.Step.Deal =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.state self identity s2 incoming
        | session.Step.State =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.answer self setup1 identity s2 incoming
        | session.Step.Answer =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.settle self setup1 identity s2 incoming
        | session.Step.File =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.echo self setup1 identity s2 incoming
        | session.Step.Echo =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.coin self setup1 identity s2 incoming
        | session.Step.Coin =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.spread self setup1 identity s2 incoming
        | session.Step.Spread =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.gather self setup1 identity s2 incoming
        | session.Step.Gather =>
          let s2 := alloc.vec.Vec.deref val
          session.Member.show self setup1 identity s2 incoming
        | session.Step.Show => ok (core.result.Result.Err Abort.Order, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1, self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [varve::session::{varve::session::Member}::check_again]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.check_again
  (self : session.Member) (setup1 : setup.Setup) (incoming : Slice Std.U8)
  (reply : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← count.says reply setup1.n count.COMPLAINT
  if i = 0#usize
  then ok (core.result.Result.Ok ())
  else
    let o ← core.option.Option.as_ref self.frame
    let r ← session.need o
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self.roster
      let b ← count.names self.sid val.run s
      if b
      then
        let s1 := alloc.vec.Vec.deref self.roster
        let i1 := alloc.vec.Vec.len self.join
        let s2 := alloc.vec.Vec.deref val.members
        let b1 ← count.lists s1 i1 s2
        if b1
        then
          let seed ← count.kem_seed self.seed
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) seed
          let v ← ext.kem_key a
          let s3 := alloc.vec.Vec.deref v
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U8) self.join { «end» := wire.CAPSULE }
          let b2 ← wire.same s3 s4
          if b2
          then
            let i2 ← 1#isize + 1#isize
            let i3 ← lift (IScalar.hcast .U8 i2)
            let r1 ← log.read setup1.n self.keys val.run i3 self.me incoming
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let a1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) seed
              let z ← ext.kem_expanded a1
              let v1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z
              let s5 := alloc.vec.Vec.deref v1
              let s6 := alloc.vec.Vec.deref val1
              let b3 ← count.fail_again val self.me s5 reply s6 incoming
              if b3
              then
                let i4 ← count.says reply setup1.n count.GOOD
                if i4 < setup1.t
                then ok (core.result.Result.Err Abort.TooFew)
                else ok (core.result.Result.Ok ())
              else ok (core.result.Result.Err Abort.Signing)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
          else ok (core.result.Result.Err Abort.Signing)
        else ok (core.result.Result.Err Abort.Signing)
      else ok (core.result.Result.Err Abort.Signing)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual

/-- [varve::session::{varve::session::Member}::guarded]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.guarded
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let (r, self1) ← session.Member.step self setup1 identity incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let r1 ← session.Member.check_again self1 setup1 incoming s
    match r1 with
    | core.result.Result.Ok _ => ok (core.result.Result.Ok val, self1)
    | core.result.Result.Err abort =>
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) val
      let self2 ← session.Member.erase self1
      let s1 ← source.Source.spent
      let s2 ← source.Source.spent
      match abort with
      | Abort.Malformed =>
        ok (core.result.Result.Err Abort.Malformed,
          {
            self2
              with
              last := (some session.Step.Show),
              seed := s1,
              bound := s2,
              signer := none,
              dealt := none,
              held := (alloc.vec.Vec.new count.Held),
              carry := none
          })
      | Abort.TooFew =>
        ok (core.result.Result.Err Abort.TooFew,
          {
            self2
              with
              last := (some session.Step.Show),
              seed := s1,
              bound := s2,
              signer := none,
              dealt := none,
              held := (alloc.vec.Vec.new count.Held)
          })
      | Abort.Order =>
        ok (core.result.Result.Err Abort.Order,
          {
            self2
              with
              last := (some session.Step.Show),
              seed := s1,
              bound := s2,
              signer := none,
              dealt := none,
              held := (alloc.vec.Vec.new count.Held),
              carry := none
          })
      | Abort.Signing =>
        ok (core.result.Result.Err Abort.Signing,
          {
            self2
              with
              last := (some session.Step.Show),
              seed := s1,
              bound := s2,
              signer := none,
              dealt := none,
              held := (alloc.vec.Vec.new count.Held),
              carry := none
          })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [varve::session::{varve::session::Member}::round]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.round
  (self : session.Member) (setup1 : setup.Setup) (identity : setup.Identity)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Member)
  := do
  let _ ← wire.wipe_stack
  let b ← setup.Setup.lists setup1 identity self.me
  if b
  then
    match self.last with
    | none => session.Member.step self setup1 identity incoming
    | some s =>
      match s with
      | session.Step.Join => session.Member.step self setup1 identity incoming
      | session.Step.Deal =>
        session.Member.guarded self setup1 identity incoming
      | session.Step.State => session.Member.step self setup1 identity incoming
      | session.Step.Answer =>
        session.Member.step self setup1 identity incoming
      | session.Step.File => session.Member.step self setup1 identity incoming
      | session.Step.Echo => session.Member.step self setup1 identity incoming
      | session.Step.Coin => session.Member.step self setup1 identity incoming
      | session.Step.Spread =>
        session.Member.step self setup1 identity incoming
      | session.Step.Gather =>
        session.Member.step self setup1 identity incoming
      | session.Step.Show => session.Member.step self setup1 identity incoming
  else ok (core.result.Result.Err Abort.Order, self)

/-- [varve::session::{varve::session::Member}::finish]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.finish
  (self : session.Member) (setup1 : setup.Setup) (incoming : Slice Std.U8) :
  Result ((core.result.Result session.Done Abort) × session.Member)
  := do
  let s ← lift (Array.to_slice self.sid)
  let s1 ← lift (Array.to_slice setup1.sid)
  let b ← wire.same s s1
  if b
  then
    match self.table with
    | none => ok (core.result.Result.Err Abort.Order, self)
    | some table1 =>
      let root ← table.Table.root table1
      let i ← 1#isize + 9#isize
      let i1 ← lift (IScalar.hcast .U8 i)
      let r ← log.read setup1.n setup1.keys setup1.sid i1 self.me incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref val
        let r1 ← session.collect setup1 root s2 incoming
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (o, o1) := core.option.Option.take self.table
          let r2 ← session.need o
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (o2, o3) := core.option.Option.take self.carry
            ok (core.result.Result.Ok
              { table := val2, proof := val1, carry := o2 },
              { self with carry := o3, table := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                session.Done (core.convert.FromSame Abort) residual
            ok (r3, { self with table := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              session.Done (core.convert.FromSame Abort) residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.Done (core.convert.FromSame Abort) residual
        ok (r1, self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [varve::session::{varve::session::Member}::table]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.impl.table
  (self : session.Member) : Result (Option table.Table) := do
  ok self.table

/-- [varve::session::{varve::session::Member}::joins]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.joins
  (self : session.Member) : Result (Option (Slice Std.U8)) := do
  let o ← core.option.Option.as_ref self.frame
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.roster
    let b ← count.names self.sid val.run s
    if b
    then let s1 := alloc.vec.Vec.deref self.roster
         ok (some s1)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Slice Std.U8) residual

/-- [varve::session::{varve::session::Member}::take_carry]:
    Source: 'varve/src/session.rs' -/
def _root_.varve.session.Member.take_carry
  (self : session.Member) :
  Result ((Option session.Carry) × session.Member)
  := do
  let (o, o1) := core.option.Option.take self.carry
  ok (o, { self with carry := o1 })

/-- Trait implementation: [varve::session::{impl core::ops::drop::Drop for varve::session::Member}]
    Source: 'varve/src/session.rs' -/
@[reducible]
def _root_.varve.session.Member.Insts.CoreOpsDropDrop : core.ops.drop.Drop session.Member
  := {
  drop := session.Member.Insts.CoreOpsDropDrop.drop
}

end varve
