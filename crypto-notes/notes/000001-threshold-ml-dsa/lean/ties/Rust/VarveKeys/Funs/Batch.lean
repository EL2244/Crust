-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.VarveKeys.Types
import Rust.VarveKeys.Ext
import Rust.VarveKeys.Funs.AllocSrcVecMod
import Rust.VarveKeys.Funs.CoreSrcOption
import Rust.VarveKeys.Funs.Key
import Rust.VarveKeys.Funs.Ring
import Rust.VarveKeys.Funs.Secret
import Rust.VarveKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys

variable [X : Ext]

/-- [varve_keys::batch::{impl core::clone::Clone for varve_keys::batch::Step}::clone]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Step.Insts.CoreCloneClone.clone
  (self : batch.Step) : Result batch.Step := do
  ok self

/-- Trait implementation: [varve_keys::batch::{impl core::clone::Clone for varve_keys::batch::Step}]
    Source: 'varve-keys/src/batch.rs' -/
@[reducible]
def _root_.varve_keys.batch.Step.Insts.CoreCloneClone : core.clone.Clone batch.Step := {
  clone := batch.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve_keys::batch::{impl core::marker::Copy for varve_keys::batch::Step}]
    Source: 'varve-keys/src/batch.rs' -/
@[reducible]
def _root_.varve_keys.batch.Step.Insts.CoreMarkerCopy : core.marker.Copy batch.Step := {
  cloneInst := batch.Step.Insts.CoreCloneClone
}

/-- [varve_keys::batch::{impl core::fmt::Debug for varve_keys::batch::Step}::fmt]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Step.Insts.CoreFmtDebug.fmt
  (self : batch.Step) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | batch.Step.Join => core.fmt.Formatter.write_str f (Rust.toStr "Join")
  | batch.Step.Deal => core.fmt.Formatter.write_str f (Rust.toStr "Deal")
  | batch.Step.State => core.fmt.Formatter.write_str f (Rust.toStr "State")
  | batch.Step.Spread => core.fmt.Formatter.write_str f (Rust.toStr "Spread")
  | batch.Step.Gather => core.fmt.Formatter.write_str f (Rust.toStr "Gather")
  | batch.Step.Decide => core.fmt.Formatter.write_str f (Rust.toStr "Decide")
  | batch.Step.Reveal => core.fmt.Formatter.write_str f (Rust.toStr "Reveal")
  | batch.Step.Digits => core.fmt.Formatter.write_str f (Rust.toStr "Digits")
  | batch.Step.SpreadKeys =>
    core.fmt.Formatter.write_str f (Rust.toStr "SpreadKeys")
  | batch.Step.GatherKeys =>
    core.fmt.Formatter.write_str f (Rust.toStr "GatherKeys")
  | batch.Step.Show => core.fmt.Formatter.write_str f (Rust.toStr "Show")

/-- Trait implementation: [varve_keys::batch::{impl core::fmt::Debug for varve_keys::batch::Step}]
    Source: 'varve-keys/src/batch.rs' -/
@[reducible]
def _root_.varve_keys.batch.Step.Insts.CoreFmtDebug : core.fmt.Debug batch.Step := {
  fmt := batch.Step.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [varve_keys::batch::{impl core::marker::StructuralPartialEq for varve_keys::batch::Step}]
    Source: 'varve-keys/src/batch.rs' -/
@[reducible]
def _root_.varve_keys.batch.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq batch.Step := {
}

/-- [varve_keys::batch::{impl core::cmp::PartialEq<varve_keys::batch::Step> for varve_keys::batch::Step}::eq]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Step.Insts.CoreCmpPartialEqStep.eq
  (self : batch.Step) (other : batch.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [varve_keys::batch::{impl core::cmp::PartialEq<varve_keys::batch::Step> for varve_keys::batch::Step}]
    Source: 'varve-keys/src/batch.rs' -/
@[reducible]
impl_def batch.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq batch.Step
  batch.Step := {
  eq := batch.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    batch.Step.Insts.CoreCmpPartialEqStep
}

/-- [varve_keys::batch::{impl core::cmp::Eq for varve_keys::batch::Step}::assert_fields_are_eq]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : batch.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [varve_keys::batch::{impl core::cmp::Eq for varve_keys::batch::Step}]
    Source: 'varve-keys/src/batch.rs' -/
@[reducible]
def _root_.varve_keys.batch.Step.Insts.CoreCmpEq : core.cmp.Eq batch.Step := {
  partialEqInst := batch.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := batch.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [varve_keys::batch::need]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.need
  {T : Type} (value : Option T) :
  Result (core.result.Result T varve.Abort)
  := do
  match value with
  | none => ok (core.result.Result.Err varve.Abort.TooFew)
  | some value1 => ok (core.result.Result.Ok value1)

/-- [varve_keys::batch::parted]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.parted (step : batch.Step) : Result Bool := do
  let b ← batch.Step.Insts.CoreCmpPartialEqStep.eq step batch.Step.Deal
  if b
  then ok true
  else
    let b1 ← batch.Step.Insts.CoreCmpPartialEqStep.eq step batch.Step.Spread
    if b1
    then ok true
    else batch.Step.Insts.CoreCmpPartialEqStep.eq step batch.Step.SpreadKeys

/-- [varve_keys::batch::of_parties]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.of_parties_loop.body
  (parties : Slice Std.U16) (step : batch.Step) (posts : Slice varve.log.Post)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec varve.log.Post)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    varve.log.Post)) (alloc.vec.Vec varve.log.Post))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize posts i
    let post ← varve.log.Post.Insts.CoreCloneClone.clone p
    let b ← batch.parted step
    let (iter2, post1) ←
      if b
      then ok (iter1, post)
      else
        do
        let b1 ← alloc.vec.Vec.is_empty Global post.parts
        let s ←
          if b1
          then ok post.body
          else ok { post.body with «from» := post.body.to }
        ok (iter1, { post with body := s })
    let o1 ← varve.setup.place parties post1.sender
    let b1 := core.option.Option.is_some o1
    if b1
    then let out1 ← alloc.vec.Vec.push out post1
         ok (cont (iter2, out1))
    else ok (cont (iter2, out))

/-- [varve_keys::batch::of_parties]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.of_parties_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U16)
  (step : batch.Step) (posts : Slice varve.log.Post)
  (out : alloc.vec.Vec varve.log.Post) :
  Result (alloc.vec.Vec varve.log.Post)
  := do
  loop
    (fun (iter1, out1) => batch.of_parties_loop.body parties step posts iter1
      out1)
    (iter, out)

/-- [varve_keys::batch::of_parties]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.of_parties
  (parties : Slice Std.U16) (step : batch.Step) (posts : Slice varve.log.Post)
  :
  Result (alloc.vec.Vec varve.log.Post)
  := do
  let i := Slice.len posts
  batch.of_parties_loop { start := 0#usize, «end» := i } parties step posts
    (alloc.vec.Vec.new varve.log.Post)

/-- [varve_keys::batch::certified]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.certified
  (setup : varve.setup.Setup) (table_root : Array Std.U8 48#usize)
  (keys_root : Array Std.U8 48#usize) (proof : Slice Std.U8) :
  Result Bool
  := do
  let i ← 17#isize + 10#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  let a ← hash.shown table_root keys_root
  varve.session.proved setup i1 a proof

/-- [varve_keys::batch::lacking]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.lacking_loop.body
  (step : batch.Step) (posts : Slice varve.log.Post)
  (iter : core.ops.range.Range Std.Usize) (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    if any
    then ok (cont (iter1, true))
    else
      let b ← batch.parted step
      if b
      then
        let p ← Slice.index_usize posts i
        let i1 := alloc.vec.Vec.len p.parts
        if i1 > 1#usize
        then
          let p1 ← Slice.index_usize posts i
          let any1 := core.option.Option.is_none p1.part
          ok (cont (iter1, any1))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))

/-- [varve_keys::batch::lacking]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.lacking_loop
  (iter : core.ops.range.Range Std.Usize) (step : batch.Step)
  (posts : Slice varve.log.Post) (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => batch.lacking_loop.body step posts iter1 any1)
    (iter, any)

/-- [varve_keys::batch::lacking]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.lacking
  (parties : Slice Std.U16) (step : batch.Step) (posts : Slice varve.log.Post)
  :
  Result Bool
  := do
  let i := Slice.len posts
  let i1 := Slice.len parties
  let i2 := Slice.len posts
  batch.lacking_loop { start := 0#usize, «end» := i2 } step posts (i < i1)

/-- [varve_keys::batch::add_new]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.add_new_loop.body
  (parties : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some i =>
    let s := alloc.vec.Vec.deref list
    let i1 ← Slice.index_usize parties i
    let o1 ← varve.setup.place s i1
    let b := core.option.Option.is_none o1
    if b
    then
      let i2 ← Slice.index_usize parties i
      let list1 ← alloc.vec.Vec.push list i2
      ok (cont (iter1, list1))
    else ok (cont (iter1, list))

/-- [varve_keys::batch::add_new]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.add_new_loop
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.U16)
  (parties : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, list1) => batch.add_new_loop.body parties iter1 list1)
    (iter, list)

/-- [varve_keys::batch::add_new]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.add_new
  (list : alloc.vec.Vec Std.U16) (parties : Slice Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len parties
  batch.add_new_loop { start := 0#usize, «end» := i } list parties

/-- [varve_keys::batch::sharings]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.sharings
  (setup : varve.setup.Setup) (frame : varve.deal.Frame) :
  Result varve.deal.Frame
  := do
  let i := alloc.vec.Vec.len frame.members
  let rows ← i - setup.f
  let i1 ← secret.SQUARES
  let i2 ← i1 + secret.DIGITS
  let i3 ← setup.plan.count * i2
  let i4 ← core.num.Usize.div_ceil i3 rows
  let v ←
    alloc.vec.Vec.push frame.sharings
      ({ degree := setup.f, len := i4, zero := false } : varve.deal.Sharing)
  let i5 ← 2#usize * setup.f
  let i6 ← secret.SQUARES
  let i7 ← setup.plan.count * i6
  let i8 ← core.num.Usize.div_ceil i7 rows
  let v1 ←
    alloc.vec.Vec.push v ({ degree := i5, len := i8, zero := true } :
      varve.deal.Sharing)
  ok { frame with sharings := v1 }

/-- [varve_keys::batch::deal]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.deal
  (frame : varve.deal.Frame) (me : Std.U16) (seed : varve.source.Source) :
  Result (Option varve.deal.Dealt)
  := do
  let bound ← varve.source.Source.under seed frame.run
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      varve.deal.Sharing) frame.sharings 0#usize
  let uniform ← varve.source.Source.values bound 4#u8 0#u16 s.len
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U16)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ uniform, z ]))
  varve.deal.Frame.deal frame me s1 bound

/-- [varve_keys::batch::raise]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.raise_loop.body
  («by» : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (powers : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some k =>
    let power ← Slice.index_usize powers k
    let i ← Slice.index_usize «by» k
    let i1 ← varve.field.mul power i
    let s ← Slice.update powers k i1
    ok (cont (iter1, s))

/-- [varve_keys::batch::raise]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.raise_loop
  (iter : core.ops.range.Range Std.Usize) (powers : Slice Std.U16)
  («by» : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, powers1) => batch.raise_loop.body «by» iter1 powers1)
    (iter, powers)

/-- [varve_keys::batch::raise]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.raise
  (powers : Slice Std.U16) («by» : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  let i := Slice.len powers
  batch.raise_loop { start := 0#usize, «end» := i } powers «by»

/-- [varve_keys::batch::power_sums]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.power_sums_loop.body
  (dealers : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (len : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × (alloc.vec.Vec Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let s := alloc.vec.Vec.deref powers
    let s1 := alloc.vec.Vec.deref all
    let v ← varve.field.combine s rows s1 0#usize len
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut powers)
    let s4 ← batch.raise s3 dealers
    let powers1 := deref_mut_back s4
    ok (cont (iter1, powers1, out1))

/-- [varve_keys::batch::power_sums]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.power_sums_loop
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (powers : alloc.vec.Vec Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, powers1, out1) => batch.power_sums_loop.body dealers rows len
      all iter1 powers1 out1)
    (iter, powers, out)

/-- [varve_keys::batch::power_sums]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.power_sums
  (f : Std.Usize) (dealers : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len dealers
  let all ← varve.field.first i
  let i1 := Slice.len dealers
  let powers ← alloc.vec.from_elem core.clone.CloneU16 1#u16 i1
  let i2 := Slice.len dealers
  let i3 ← i2 - f
  let i4 ← len * i3
  let out := alloc.vec.Vec.with_capacity Std.U16 i4
  let i5 := Slice.len dealers
  let i6 ← i5 - f
  batch.power_sums_loop { start := 0#usize, «end» := i6 } dealers rows len all
    powers out

/-- [varve_keys::batch::extract]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.extract_loop.body
  (kind : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (shares : Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) ((Slice (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16)))) × (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shares, rows))
  | some k =>
    let (v, index_mut_back) ← Slice.index_mut_usize shares k
    let (z, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) v kind
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) z
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U16) v1
    let rows1 ← alloc.vec.Vec.push rows v2
    let z1 := deref_mut_back v3
    let v4 := index_mut_back1 z1
    let s := index_mut_back v4
    ok (cont (iter1, s, rows1))

/-- [varve_keys::batch::extract]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.extract_loop
  (iter : core.ops.range.Range Std.Usize)
  (shares : Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  (kind : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result ((Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, shares1, rows1) => batch.extract_loop.body kind iter1 shares1
      rows1)
    (iter, shares, rows)

/-- [varve_keys::batch::extract]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.extract
  (f : Std.Usize) (dealers : Slice Std.U16)
  (shares : Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  (kind : Std.Usize) (len : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U16)) × (Slice (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))))
  := do
  let i := Slice.len dealers
  let (shares1, rows) ←
    batch.extract_loop { start := 0#usize, «end» := i } shares kind
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))
  let s := alloc.vec.Vec.deref rows
  let v ← batch.power_sums f dealers s len
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut rows)
  let _ ← varve.deal.wipe s1
  ok (out, shares1)

/-- [varve_keys::batch::add_squares]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.add_squares_loop.body
  (values : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (list : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some i =>
    let zeta ← Slice.index_usize list i
    let i1 ← Slice.index_usize values i
    let i2 ← Slice.index_usize values i
    let i3 ← varve.field.mul i1 i2
    let i4 ← varve.field.add zeta i3
    let s ← Slice.update list i i4
    ok (cont (iter1, s))

/-- [varve_keys::batch::add_squares]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.add_squares_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U16)
  (values : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, list1) => batch.add_squares_loop.body values iter1 list1)
    (iter, list)

/-- [varve_keys::batch::add_squares]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.add_squares
  (list : Slice Std.U16) (values : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  let i := Slice.len list
  batch.add_squares_loop { start := 0#usize, «end» := i } list values

/-- [varve_keys::batch::squares]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.squares
  (setup : varve.setup.Setup) (frame : varve.deal.Frame)
  (shares : Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  :
  Result (((zeroize.Zeroizing (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) × (Slice (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16)))))
  := do
  let s := alloc.vec.Vec.deref frame.members
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      varve.deal.Sharing) frame.sharings 0#usize
  let (values, shares1) ← batch.extract setup.f s shares 0#usize s1.len
  let s2 := alloc.vec.Vec.deref frame.members
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      varve.deal.Sharing) frame.sharings 1#usize
  let (list, shares2) ← batch.extract setup.f s2 shares1 1#usize s3.len
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) list
  let i ← secret.SQUARES
  let i1 ← setup.plan.count * i
  let v1 ← alloc.vec.Vec.truncate Global v i1
  let list1 := deref_mut_back v1
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) list1
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) values
  let s5 := alloc.vec.Vec.deref v3
  let s6 ← batch.add_squares s4 s5
  let s7 := alloc.vec.Vec.deref frame.members
  let v4 := deref_mut_back2 s6
  let list2 := deref_mut_back1 v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) list2
  let s8 := alloc.vec.Vec.deref v5
  let parts ← varve.open.spread setup.n setup.f s7 s8
  ok ((values, parts), shares2)

/-- [varve_keys::batch::width]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.width (setup : varve.setup.Setup) : Result Std.Usize := do
  let i ← secret.SQUARES
  let i1 ← setup.plan.count * i
  varve.open.columns setup.f i1

/-- [varve_keys::batch::points_of]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.points_of_loop.body
  (iter : core.ops.range.Range Std.Usize) (counted : Slice varve.count.Held)
  (shares : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  Std.U16)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    varve.count.Held) × (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16))))) ((alloc.vec.Vec (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) × (Slice varve.count.Held)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shares, counted))
  | some k =>
    let (h, index_mut_back) ← Slice.index_mut_usize counted k
    let (o1, o2) := core.option.Option.take h.shares
    match o1 with
    | none =>
      let s := index_mut_back { h with shares := o2 }
      ok (cont (iter1, s, shares))
    | some points =>
      let shares1 ← alloc.vec.Vec.push shares points
      let s := index_mut_back { h with shares := o2 }
      ok (cont (iter1, s, shares1))

/-- [varve_keys::batch::points_of]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.points_of_loop
  (iter : core.ops.range.Range Std.Usize) (counted : Slice varve.count.Held)
  (shares : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  Std.U16)))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U16)))) × (Slice varve.count.Held))
  := do
  loop
    (fun (iter1, counted1, shares1) => batch.points_of_loop.body iter1 counted1
      shares1)
    (iter, counted, shares)

/-- [varve_keys::batch::points_of]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.points_of
  (counted : Slice varve.count.Held) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U16)))) × (Slice varve.count.Held))
  := do
  let i := Slice.len counted
  batch.points_of_loop { start := 0#usize, «end» := i } counted
    (alloc.vec.Vec.new (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U16))))

/-- [varve_keys::batch::add_key]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.add_key
  (both : Slice Std.U16) (rho : Array Std.U8 32#usize) (tail : Slice Std.U16)
  (list : alloc.vec.Vec Std.U16) :
  Result ((Slice Std.U16) × (alloc.vec.Vec Std.U16))
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) both { «end» := ring.VECTOR }
  let v ← secret.pack s
  let offset ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) offset
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ← varve.field.sub_assign s1 tail
  let both1 ← ring.ntt both
  let s3 ← lift (Array.to_slice rho)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) both1 { «end» := ring.VECTOR }
  let v2 ← ring.matrix_times s3 s4
  let vector ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v2
  let (v3, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) vector
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) both1
      { start := ring.VECTOR }
  let s7 ← varve.field.add_assign s5 s6
  let v4 := deref_mut_back3 s7
  let vector1 := deref_mut_back2 v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) vector1
  let s8 := alloc.vec.Vec.deref v5
  let list1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 list s8
  let v6 := deref_mut_back1 s2
  let offset1 := deref_mut_back v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) offset1
  let s9 := alloc.vec.Vec.deref v7
  let list2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 list1 s9
  ok (both1, list2)

/-- [varve_keys::batch::keyed]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.keyed_loop.body
  (values : Slice Std.U16) (squares : Slice Std.U16) (digits : Slice Std.U16)
  (tails : Slice Std.U16) (roots : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (ranks : alloc.vec.Vec Std.Usize)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize))
  (list : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec
    Std.U16)) ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array Std.U8
    32#usize)) × (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ranks, seeds, list))
  | some rank =>
    let i ← secret.SQUARES
    let «from» ← rank * i
    let i1 ← rank + 1#usize
    let i2 ← secret.SQUARES
    let «to» ← i1 * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) values { start := «from», «end» := «to» }
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) squares { start := «from», «end» := «to» }
    let s2 := alloc.vec.Vec.deref roots
    let o1 ← secret.secret s s1 s2
    match o1 with
    | none => ok (cont (iter1, ranks, seeds, list))
    | some both =>
      let i3 ← rank * secret.DIGITS
      let i4 ← rank + 1#usize
      let i5 ← i4 * secret.DIGITS
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U16) digits
          { start := i3, «end» := i5 }
      let rho ← secret.matrix_seed s3
      let ranks1 ← alloc.vec.Vec.push ranks rank
      let seeds1 ← alloc.vec.Vec.push seeds rho
      let b ← core.slice.Slice.is_empty tails
      if b
      then ok (cont (iter1, ranks1, seeds1, list))
      else
        let (v, _) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) both
        let (s4, _) ← lift (alloc.vec.Vec.deref_mut v)
        let i6 ← rank * varve.setup.TAIL
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) tails
            { start := i6 }
        let (_, list1) ← batch.add_key s4 rho s5 list
        ok (cont (iter1, ranks1, seeds1, list1))

/-- [varve_keys::batch::keyed]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.keyed_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U16)
  (squares : Slice Std.U16) (digits : Slice Std.U16) (tails : Slice Std.U16)
  (roots : alloc.vec.Vec Std.U16) (ranks : alloc.vec.Vec Std.Usize)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize))
  (list : alloc.vec.Vec Std.U16) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, ranks1, seeds1, list1) => batch.keyed_loop.body values squares
      digits tails roots iter1 ranks1 seeds1 list1)
    (iter, ranks, seeds, list)

/-- [varve_keys::batch::keyed]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.keyed
  (keys : Std.Usize) (values : Slice Std.U16) (squares : Slice Std.U16)
  (digits : Slice Std.U16) (tails : Slice Std.U16) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  let roots ← secret.inverse_roots
  let i ← ring.VECTOR + varve.setup.TAIL
  let i1 ← keys * i
  let list := alloc.vec.Vec.with_capacity Std.U16 i1
  let (ranks, seeds, list1) ←
    batch.keyed_loop { start := 0#usize, «end» := keys } values squares digits
      tails roots (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new (Array
      Std.U8 32#usize)) list
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) list1
  ok (ranks, seeds, z)

/-- [varve_keys::batch::opened]: loop body 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop_body]
def _root_.varve_keys.batch.opened_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool) (run : Array Std.U8 48#usize)
  (ranks : Slice Std.Usize) (seeds : Slice (Array Std.U8 32#usize))
  (list : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Option key.Key)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option key.Key))) (alloc.vec.Vec (Option key.Key)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some k =>
    let i5 ← ring.VECTOR + varve.setup.TAIL
    let «from» ← k * i5
    let i6 ← Slice.index_usize ranks k
    let view ←
      varve.setup.Plan.keyed
        {
          views := i,
          spare := i1,
          first := i2,
          every := i3,
          count := i4,
          timely := b
        } i6
    let i7 ← «from» + ring.VECTOR
    let vector ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) list { start := «from», «end» := i7 }
    let i8 ← «from» + ring.VECTOR
    let i9 ← «from» + ring.VECTOR
    let i10 ← i9 + varve.setup.TAIL
    let offset ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) list { start := i8, «end» := i10 }
    let a1 ← Slice.index_usize seeds k
    let k1 ← key.Key.new a run view vector a1 offset
    let i11 ← Slice.index_usize ranks k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        key.Key)) keys i11
    let keys1 := index_mut_back (some k1)
    ok (cont (iter1, keys1))

/-- [varve_keys::batch::opened]: loop 0:
    Source: 'varve-keys/src/batch.rs' -/
@[rust_loop]
def _root_.varve_keys.batch.opened_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (run : Array Std.U8 48#usize)
  (ranks : Slice Std.Usize) (seeds : Slice (Array Std.U8 32#usize))
  (list : Slice Std.U16) (keys : alloc.vec.Vec (Option key.Key)) :
  Result (alloc.vec.Vec (Option key.Key))
  := do
  loop
    (fun (iter1, keys1) => batch.opened_loop.body a i i1 i2 i3 i4 b run ranks
      seeds list iter1 keys1)
    (iter, keys)

/-- [varve_keys::batch::opened]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.opened
  (setup : varve.setup.Setup) (run : Array Std.U8 48#usize)
  (ranks : Slice Std.Usize) (seeds : Slice (Array Std.U8 32#usize))
  (list : Slice Std.U16) :
  Result (alloc.vec.Vec (Option key.Key))
  := do
  let keys ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      key.Key.Insts.CoreCloneClone) none setup.plan.count
  let i := Slice.len ranks
  batch.opened_loop { start := 0#usize, «end» := i } setup.sid setup.plan.views
    setup.plan.spare setup.plan.first setup.plan.every setup.plan.count
    setup.plan.timely run ranks seeds list keys

/-- [varve_keys::blame::{varve_keys::blame::Record}::new]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Record.new : Result blame.Record := do
  ok (alloc.vec.Vec.new blame.Seen)

/-- [varve_keys::batch::{varve_keys::batch::Member}::start]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.start
  (setup : varve.setup.Setup) (me : Std.U16)
  (table_root : Array Std.U8 48#usize) (run : Array Std.U8 48#usize)
  (carry : varve.session.Carry) :
  Result (core.result.Result batch.Member varve.session.Carry)
  := do
  let s ← varve.session.Carry.impl.faulty carry
  let active ← varve.setup.others setup.n s
  let i := alloc.vec.Vec.len active
  let s1 ← varve.session.Carry.impl.faulty carry
  let i1 := Slice.len s1
  let i2 ← i + i1
  let sizes : Bool ←
    if i2 = setup.n
    then
      do
      let s2 ← varve.session.Carry.impl.faulty carry
      let i3 := Slice.len s2
      ok (i3 <= setup.f)
    else ok false
  if sizes
  then
    let s2 ← varve.session.Carry.impl.seed carry
    let i3 ← varve.source.Source.impl.owner s2
    if i3 != me
    then ok (core.result.Result.Err carry)
    else
      let a ← varve.session.Carry.impl.sid carry
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a setup.sid
      if b
      then ok (core.result.Result.Err carry)
      else
        let a1 ← varve.session.Carry.impl.run carry
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 run
        if b1
        then ok (core.result.Result.Err carry)
        else
          let k ← varve.session.Carry.impl.keys carry
          let s3 := alloc.vec.Vec.deref active
          let b2 ← varve.setup.Keyring.holds k s3
          if b2
          then
            let s4 := alloc.vec.Vec.deref active
            let o ← varve.setup.place s4 me
            let b3 := core.option.Option.is_none o
            if b3
            then ok (core.result.Result.Err carry)
            else
              let i4 ← varve.session.Carry.impl.batch carry
              if i4 < 1#usize
              then ok (core.result.Result.Err carry)
              else
                let i5 ← varve.session.Carry.impl.batch carry
                let i6 ← setup.f + 1#usize
                if i5 > i6
                then ok (core.result.Result.Err carry)
                else
                  if setup.plan.count = 0#usize
                  then ok (core.result.Result.Err carry)
                  else
                    let i7 ← varve.session.Carry.impl.batch carry
                    let s5 ← varve.session.Carry.impl.faulty carry
                    let a2 ← varve.setup.set_bytes s5
                    let base ← hash.batch table_root i7 a2
                    let s6 ← varve.session.Carry.impl.seed carry
                    let o1 ← varve.count.signer s6
                    match o1 with
                    | none => ok (core.result.Result.Err carry)
                    | some p =>
                      let (signer, _) := p
                      let s7 ← varve.session.Carry.impl.seed carry
                      let s8 ← varve.source.Source.under s7 base
                      let z ← varve.source.Source.key s8 8#u8 0#u16
                      let a3 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (Array.Insts.ZeroizeZeroize 32#usize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes)) z
                      let s9 ← varve.source.Source.new a3 me base
                      let s10 ← varve.session.Carry.impl.seed carry
                      let s11 ← varve.source.Source.under s10 base
                      let z1 ← varve.source.Source.key s11 3#u8 0#u16
                      let a4 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (Array.Insts.ZeroizeZeroize 32#usize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes)) z1
                      let s12 ← varve.source.Source.new a4 me base
                      let z2 ←
                        zeroize.Zeroizing.new
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          U16.Insts.ZeroizeDefaultIsZeroes)) (alloc.vec.Vec.new
                          Std.U16)
                      let r ← blame.Record.new
                      ok (core.result.Result.Ok
                        {
                          me,
                          last := none,
                          context := base,
                          base,
                          run,
                          table_root,
                          active,
                          seed := s9,
                          hedge := s12,
                          frame := none,
                          own :=
                            (alloc.vec.Vec.new
                              (zeroize.Zeroizing
                              (alloc.vec.Vec
                              Std.U16))),
                          held := (alloc.vec.Vec.new varve.count.Held),
                          counted := base,
                          values := z2,
                          squares := (alloc.vec.Vec.new Std.U16),
                          ranks := (alloc.vec.Vec.new Std.Usize),
                          seeds := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
                          carry,
                          signer := (some signer),
                          record := r,
                          keys := none
                        })
          else ok (core.result.Result.Err carry)
  else ok (core.result.Result.Err carry)

/-- [varve_keys::batch::{varve_keys::batch::Member}::new]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.new
  (setup : varve.setup.Setup) (me : Std.U16) (table : varve.table.Table)
  (carry : varve.session.Carry) :
  Result (core.result.Result batch.Member varve.session.Carry)
  := do
  let _ ← varve.wire.wipe_stack
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 table.head.sid
      setup.sid
  if b
  then ok (core.result.Result.Err carry)
  else
    let a ← varve.table.Table.root table
    batch.Member.start setup me a table.head.run carry

/-- [varve_keys::batch::{varve_keys::batch::Member}::posted]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.posted
  (self : batch.Member) :
  Result ((Option batch.Step) × (Array Std.U8 48#usize))
  := do
  ok (self.last, self.context)

/-- [varve_keys::batch::{varve_keys::batch::Member}::erased]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.erased (self : batch.Member) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.own
  let points : Bool ←
    if b
    then
      do
      let b1 ← alloc.vec.Vec.is_empty Global self.held
      if b1
      then
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) self.values
        alloc.vec.Vec.is_empty Global v
      else ok false
    else ok false
  let b1 ← varve.source.Source.is_spent self.seed
  let seeds : Bool ←
    if b1
    then
      do
      let s ← varve.session.Carry.impl.seed self.carry
      varve.source.Source.is_spent s
    else ok false
  if points
  then
    if seeds
    then
      let s ← varve.session.Carry.impl.tails self.carry
      let b2 ← core.slice.Slice.is_empty s
      if b2
      then ok (core.option.Option.is_none self.signer)
      else ok false
    else ok false
  else ok false

/-- [varve_keys::batch::{varve_keys::batch::Member}::post]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.post
  (self : batch.Member) (identity : varve.setup.Identity) (step : batch.Step)
  (context : Array Std.U8 48#usize) (body : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let step1 := read_discriminant step
  let i ← lift (IScalar.hcast .U16 step1)
  let rnd ← varve.source.Source.key self.hedge 9#u8 i
  let b ← batch.Step.Insts.CoreCmpPartialEqStep.eq step batch.Step.Show
  if b
  then
    let sk ← varve.setup.Identity.signing_key identity
    let step2 := read_discriminant step
    let i1 ← lift (IScalar.hcast .U8 step2)
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) rnd
    let r ← varve.log.seal sk self.me context i1 body parts a
    ok (r, { self with last := (some step), context })
  else
    match self.signer with
    | none =>
      ok (core.result.Result.Err varve.Abort.Order,
        { self with last := (some step), context })
    | some key1 =>
      let step2 := read_discriminant step
      let i1 ← lift (IScalar.hcast .U8 step2)
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) rnd
      let r ← varve.log.seal key1 self.me context i1 body parts a
      ok (r, { self with last := (some step), context })

/-- [varve_keys::batch::{varve_keys::batch::Member}::void]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.void
  (self : batch.Member) (identity : varve.setup.Identity) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
  batch.Member.post self identity batch.Step.Decide self.base s s1

/-- [varve_keys::blame::{varve_keys::blame::Record}::find]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.Record.find_loop.body
  (v : alloc.vec.Vec blame.Seen) (step : batch.Step) (sender : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (found : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen) v
        i
    let step1 := read_discriminant step
    let i1 ← lift (IScalar.hcast .U8 step1)
    if s.step = i1
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
          v i
      if s1.sender = sender
      then ok (cont (iter1, o))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [varve_keys::blame::{varve_keys::blame::Record}::find]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.Record.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec blame.Seen)
  (step : batch.Step) (sender : Std.U16) (found : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, found1) => blame.Record.find_loop.body v step sender iter1
      found1)
    (iter, found)

/-- [varve_keys::blame::{varve_keys::blame::Record}::find]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Record.find
  (self : blame.Record) (step : batch.Step) (sender : Std.U16) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self
  blame.Record.find_loop { start := 0#usize, «end» := i } self step sender none

/-- [varve_keys::blame::{varve_keys::blame::Record}::add]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Record.add
  (self : blame.Record) (step : batch.Step) (post : varve.log.Post)
  (incoming : Slice Std.U8) :
  Result blame.Record
  := do
  let o ← blame.Record.find self step post.sender
  match o with
  | none =>
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := post.body.from, «end» := post.body.to }
    let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let step1 := read_discriminant step
    let i ← lift (IScalar.hcast .U8 step1)
    let v ←
      alloc.vec.Vec.push self
        ({
           step := i,
           sender := post.sender,
           id := post.id,
           body,
           twice := post.twice
         } : blame.Seen)
    ok v
  | some «at» =>
    if post.twice
    then
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          blame.Seen) self «at»
      let v := index_mut_back { s with twice := true }
      ok v
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
          self «at»
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 post.id s.id
      if b
      then
        let (s1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            blame.Seen) self «at»
        let v := index_mut_back { s1 with twice := true }
        ok v
      else ok self

/-- [varve_keys::blame::{varve_keys::blame::Record}::note]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.Record.note_loop.body
  (step : batch.Step) (posts : Slice varve.log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : blame.Record) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Record)
    blame.Record)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let p ← Slice.index_usize posts i
    let self1 ← blame.Record.add self step p incoming
    ok (cont (iter1, self1))

/-- [varve_keys::blame::{varve_keys::blame::Record}::note]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.Record.note_loop
  (iter : core.ops.range.Range Std.Usize) (self : blame.Record)
  (step : batch.Step) (posts : Slice varve.log.Post) (incoming : Slice Std.U8)
  :
  Result blame.Record
  := do
  loop
    (fun (iter1, self1) => blame.Record.note_loop.body step posts incoming
      iter1 self1)
    (iter, self)

/-- [varve_keys::blame::{varve_keys::blame::Record}::note]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Record.note
  (self : blame.Record) (step : batch.Step) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result blame.Record
  := do
  let i := Slice.len posts
  blame.Record.note_loop { start := 0#usize, «end» := i } self step posts
    incoming

/-- [varve_keys::batch::{varve_keys::batch::Member}::show]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.show
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let i := alloc.vec.Vec.len self.ranks
  let i1 ← ring.VECTOR + varve.setup.TAIL
  let len ← i * i1
  let i2 ← varve.open.columns setup.f len
  let p ← varve.open.Points.of_bodies posts incoming i2
  let o ← varve.open.Points.list p setup.f len
  let r ← batch.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.ranks
    let s1 := alloc.vec.Vec.deref self.seeds
    let s2 := alloc.vec.Vec.deref val
    let v ← batch.opened setup self.run s s1 s2
    let keys ← key.Keys.new setup self.run v
    let a ← key.Keys.root keys
    let root ← hash.shown self.table_root a
    let s3 ← lift (Array.to_slice root)
    let s4 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
    batch.Member.post { self with keys := (some keys) } identity
      batch.Step.Show setup.sid s3 s4
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
    ok (r1, self)

/-- [varve_keys::batch::{varve_keys::batch::Member}::gather_keys]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.gather_keys
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let i := alloc.vec.Vec.len self.ranks
  let i1 ← ring.VECTOR + varve.setup.TAIL
  let i2 ← i * i1
  let width ← varve.open.columns setup.f i2
  let p ← varve.open.Points.of_parts posts incoming width
  let i3 ← 2#usize * setup.f
  let i4 ← i3 + 1#usize
  let o ← varve.open.Points.open p setup.f i4
  match o with
  | none =>
    if setup.plan.timely
    then
      let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
      let s1 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      let (reply, self1) ←
        batch.Member.post self identity batch.Step.GatherKeys self.context s s1
      ok (reply, { self1 with signer := none })
    else ok (core.result.Result.Err varve.Abort.TooFew, self)
  | some values =>
    let s := alloc.vec.Vec.deref values
    let body ← varve.open.packed s
    let s1 := alloc.vec.Vec.deref body
    let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
    let (reply, self1) ←
      batch.Member.post self identity batch.Step.GatherKeys self.context s1 s2
    ok (reply, { self1 with signer := none })

/-- [varve_keys::batch::{varve_keys::batch::Member}::spread_keys]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.spread_keys
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let i ← setup.plan.count * secret.DIGITS
  let points ← varve.open.Points.of_bodies posts incoming i
  let i1 ← 2#usize * setup.f
  let i2 ← i1 + 1#usize
  let o ← varve.open.Points.open points setup.f i2
  let r ← batch.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (tails, c) ← varve.session.Carry.take_tails self.carry
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) self.values
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref self.squares
    let s2 := alloc.vec.Vec.deref val
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) tails
    let s3 := alloc.vec.Vec.deref v1
    let (ranks, seeds, list) ← batch.keyed setup.plan.count s s1 s2 s3
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) tails
    let b ← alloc.vec.Vec.is_empty Global v2
    let parts ←
      if b
      then ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      else
        do
        let s4 := alloc.vec.Vec.deref self.active
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes)) list
        let s5 := alloc.vec.Vec.deref v3
        varve.open.spread setup.n setup.f s4 s5
    let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let s5 := alloc.vec.Vec.deref parts
    let (reply, self1) ←
      batch.Member.post { self with ranks, seeds, carry := c } identity
        batch.Step.SpreadKeys self.context s4 s5
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U16)
    let s6 ← varve.source.Source.spent
    let c1 ← varve.session.Carry.spend self1.carry
    ok (reply, { self1 with seed := s6, values := z, carry := c1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reply ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
    ok (reply, self)

/-- [varve_keys::batch::{varve_keys::batch::Member}::read]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.read
  (self : batch.Member) (setup : varve.setup.Setup)
  (context : Array Std.U8 48#usize) (step : batch.Step)
  (incoming : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec varve.log.Post) varve.Abort)
  := do
  let k ← varve.session.Carry.impl.keys self.carry
  let step1 := read_discriminant step
  let i ← lift (IScalar.hcast .U8 step1)
  let r ← varve.log.read setup.n k context i self.me incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.active
    let s1 := alloc.vec.Vec.deref val
    let v ← batch.of_parties s step s1
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec varve.log.Post) (core.convert.FromSame varve.Abort)
      residual

/-- [varve_keys::batch::{varve_keys::batch::Member}::late_squares]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.late_squares
  (self : batch.Member) (setup : varve.setup.Setup) (incoming : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) varve.Abort)
  := do
  let r ← batch.Member.read self setup self.counted batch.Step.Gather incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let i ← batch.width setup
    let p ← varve.open.Points.of_ends s incoming varve.wire.DIGEST i
    let i1 ← secret.SQUARES
    let i2 ← setup.plan.count * i1
    let o ← varve.open.Points.list p setup.f i2
    batch.need o
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U16) (core.convert.FromSame varve.Abort) residual

/-- [varve_keys::batch::{varve_keys::batch::Member}::reveal]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.reveal
  (self : batch.Member) (identity : varve.setup.Identity) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let a ← varve.source.Source.impl.seed self.seed
  let seed ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s1 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
  batch.Member.post self identity batch.Step.Reveal self.base s s1

/-- [varve_keys::batch::{varve_keys::batch::Member}::go]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.go
  (self : batch.Member) : Result (Array Std.U8 48#usize) := do
  let s := alloc.vec.Vec.deref self.squares
  let v ← varve.open.packed s
  let s1 := alloc.vec.Vec.deref v
  hash.go self.counted s1

/-- [varve_keys::batch::{varve_keys::batch::Member}::follow]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.follow
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i ← varve.log.count posts incoming s
  if i >= setup.t
  then batch.Member.reveal self identity
  else
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) self.values
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (core.result.Result.Err varve.Abort.TooFew, self)
    else
      let b1 ← alloc.vec.Vec.is_empty Global self.squares
      if b1
      then
        let r ← batch.Member.late_squares self setup incoming
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let a ← batch.Member.go { self with squares := val }
          let s1 ← lift (Array.to_slice a)
          let i1 ← varve.log.count posts incoming s1
          if i1 < setup.t
          then
            ok (core.result.Result.Err varve.Abort.TooFew,
              { self with squares := val })
          else
            let i2 ← secret.SQUARES
            let «from» ← setup.plan.count * i2
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U16.Insts.ZeroizeDefaultIsZeroes)) self.values
            let i3 ← setup.plan.count * secret.DIGITS
            let i4 ← «from» + i3
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U16) v1 { start := «from», «end» := i4 }
            let body ← varve.open.packed s2
            let a1 ← batch.Member.go { self with squares := val }
            let s3 := alloc.vec.Vec.deref body
            let s4 ←
              lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
            batch.Member.post { self with squares := val } identity
              batch.Step.Digits a1 s3 s4
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort)
              residual
          ok (r1, self)
      else
        let a ← batch.Member.go self
        let s1 ← lift (Array.to_slice a)
        let i1 ← varve.log.count posts incoming s1
        if i1 < setup.t
        then ok (core.result.Result.Err varve.Abort.TooFew, self)
        else
          let i2 ← secret.SQUARES
          let «from» ← setup.plan.count * i2
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U16.Insts.ZeroizeDefaultIsZeroes)) self.values
          let i3 ← setup.plan.count * secret.DIGITS
          let i4 ← «from» + i3
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U16) v1 { start := «from», «end» := i4 }
          let body ← varve.open.packed s2
          let a1 ← batch.Member.go self
          let s3 := alloc.vec.Vec.deref body
          let s4 ←
            lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
          batch.Member.post self identity batch.Step.Digits a1 s3 s4

/-- [varve_keys::batch::{varve_keys::batch::Member}::wait]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.wait
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let r ← batch.Member.read self setup self.base batch.Step.Decide incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    batch.Member.follow self setup identity s incoming
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
    ok (r1, self)

/-- [varve_keys::batch::{varve_keys::batch::Member}::decide]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.decide
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let i ← batch.width setup
  let p ← varve.open.Points.of_ends posts incoming varve.wire.DIGEST i
  let i1 ← secret.SQUARES
  let i2 ← setup.plan.count * i1
  let o ← varve.open.Points.list p setup.f i2
  match o with
  | none =>
    if setup.plan.timely
    then batch.Member.void self identity
    else
      let s := alloc.vec.Vec.deref self.active
      let b ← batch.lacking s batch.Step.Gather posts
      if b
      then batch.Member.wait self setup identity incoming
      else batch.Member.void self identity
  | some squares =>
    let go ← batch.Member.go { self with squares }
    let s ← lift (Array.to_slice go)
    let s1 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
    batch.Member.post { self with squares } identity batch.Step.Decide
      self.base s s1

/-- [varve_keys::blame::read_digest]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.read_digest_loop.body
  (posts : Slice varve.log.Post) (iter : core.ops.range.Range Std.Usize)
  (ids : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ids)
  | some i =>
    let p ← Slice.index_usize posts i
    let s ← lift (Array.to_slice p.id)
    let ids1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ids s
    ok (cont (iter1, ids1))

/-- [varve_keys::blame::read_digest]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.read_digest_loop
  (iter : core.ops.range.Range Std.Usize) (posts : Slice varve.log.Post)
  (ids : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, ids1) => blame.read_digest_loop.body posts iter1 ids1)
    (iter, ids)

/-- [varve_keys::blame::read_digest]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.read_digest
  (posts : Slice varve.log.Post) : Result (Array Std.U8 48#usize) := do
  let i := Slice.len posts
  let ids ←
    blame.read_digest_loop { start := 0#usize, «end» := i } posts
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref ids
  hash.read s

/-- [varve_keys::blame::all_parts]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.all_parts_loop.body
  (active : Slice Std.U16) (posts : Slice varve.log.Post)
  (iter : core.ops.range.Range Std.Usize) (came : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done came)
  | some i =>
    let p ← Slice.index_usize posts i
    let b := core.option.Option.is_some p.part
    if b
    then
      let p1 ← Slice.index_usize posts i
      let o1 ← varve.setup.place active p1.sender
      let b1 := core.option.Option.is_some o1
      if b1
      then let came1 ← came + 1#usize
           ok (cont (iter1, came1))
      else ok (cont (iter1, came))
    else ok (cont (iter1, came))

/-- [varve_keys::blame::all_parts]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.all_parts_loop
  (iter : core.ops.range.Range Std.Usize) (active : Slice Std.U16)
  (posts : Slice varve.log.Post) (came : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, came1) => blame.all_parts_loop.body active posts iter1 came1)
    (iter, came)

/-- [varve_keys::blame::all_parts]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.all_parts
  (active : Slice Std.U16) (posts : Slice varve.log.Post) : Result Bool := do
  let i := Slice.len posts
  let came ←
    blame.all_parts_loop { start := 0#usize, «end» := i } active posts 0#usize
  let i1 := Slice.len active
  if came = i1
  then let i2 := Slice.len posts
       let i3 := Slice.len active
       ok (i2 = i3)
  else ok false

/-- [varve_keys::batch::{varve_keys::batch::Member}::gather]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.gather
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let s := alloc.vec.Vec.deref self.active
  let b ← blame.all_parts s posts
  let body ←
    if b
    then
      do
      let i ← batch.width setup
      let points ← varve.open.Points.of_parts posts incoming i
      let a ← blame.read_digest posts
      let s1 ← lift (Array.to_slice a)
      let body1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let i1 ← 2#usize * setup.f
      let i2 := alloc.vec.Vec.len self.active
      let o ← varve.open.Points.open points i1 i2
      match o with
      | none => ok body1
      | some values =>
        let s2 := alloc.vec.Vec.deref values
        varve.field.pack s2 body1
    else ok (alloc.vec.Vec.new Std.U8)
  let s1 := alloc.vec.Vec.deref body
  let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
  batch.Member.post self identity batch.Step.Gather self.counted s1 s2

/-- [varve_keys::batch::{varve_keys::batch::Member}::spread]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.spread
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let o ← core.option.Option.as_ref self.frame
  let r ← batch.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.held)
    let (_, s1) ← varve.count.tally val s posts incoming
    let v := deref_mut_back s1
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault varve.count.Held) v
    let i := alloc.vec.Vec.len self.active
    let counted ← varve.count.counted v1 i
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut counted)
    let (shares, s3) ← batch.points_of s2
    let i1 := alloc.vec.Vec.len shares
    let i2 := alloc.vec.Vec.len self.active
    if i1 < i2
    then batch.Member.void { self with held := v2 } identity
    else
      let counted1 := deref_mut_back1 s3
      let s4 := alloc.vec.Vec.deref counted1
      let a ← varve.count.digest self.context s4
      let o1 ← core.option.Option.as_ref self.frame
      let r1 ← batch.need o1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (s5, _) ← lift (alloc.vec.Vec.deref_mut shares)
        let ((values, parts), _) ← batch.squares setup val1 s5
        let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let s7 := alloc.vec.Vec.deref parts
        batch.Member.post { self with held := v2, counted := a, values }
          identity batch.Step.Spread a s6 s7
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
        ok (r2, { self with held := v2, counted := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
    ok (r1, self)

/-- [varve_keys::batch::{varve_keys::batch::Member}::state]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.state
  (self : batch.Member) (identity : varve.setup.Identity)
  (posts : Slice varve.log.Post) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let (own, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (zeroize.Zeroizing
      (alloc.vec.Vec Std.U16))) self.own
  let z ← varve.count.kem_seed self.seed
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let dk ← varve.ext.kem_expanded a
  let o ← core.option.Option.as_ref self.frame
  let r ← batch.need o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) dk
    let s := alloc.vec.Vec.deref v1
    let (held, statement) ←
      varve.count.receive val self.me s own posts incoming
    let s1 := alloc.vec.Vec.deref statement
    let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
    batch.Member.post { self with own := v, held } identity batch.Step.State
      self.context s1 s2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
    ok (r1, { self with own := v })

/-- [varve_keys::batch::{varve_keys::batch::Member}::deal]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.deal
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let frame ← varve.count.frame setup.n self.base 0#usize posts incoming
  let b ←
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU16 frame.members
      self.active
  if b
  then batch.Member.void self identity
  else
    let z ← varve.count.kem_seed self.seed
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v ← varve.ext.kem_key a
    let s := alloc.vec.Vec.deref v
    let b1 ← varve.session.posted posts incoming self.me s
    if b1
    then
      let frame1 ← batch.sharings setup frame
      let o ← batch.deal frame1 self.me self.seed
      let r ← batch.need o
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val.body
        let s2 := alloc.vec.Vec.deref val.parts
        let (reply, self1) ←
          batch.Member.post self identity batch.Step.Deal frame1.run s1 s2
        ok (reply, { self1 with frame := (some frame1), own := val.own })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let reply ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
        ok (reply, self)
    else ok (core.result.Result.Err varve.Abort.Order, self)

/-- [varve_keys::batch::{varve_keys::batch::Member}::step]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.step
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let a ← varve.session.Carry.impl.sid self.carry
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a setup.sid
  if b
  then ok (core.result.Result.Err varve.Abort.Order, self)
  else
    match self.last with
    | none =>
      let z ← varve.count.kem_seed self.seed
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let key1 ← varve.ext.kem_key a1
      let s := alloc.vec.Vec.deref key1
      let s1 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      batch.Member.post self identity batch.Step.Join self.base s s1
    | some last =>
      let r ← batch.Member.read self setup self.context last incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let last1 := read_discriminant last
        let i ← lift (IScalar.hcast .U8 last1)
        let i1 ← 17#isize + 5#isize
        let i2 ← lift (IScalar.hcast .U8 i1)
        let r1 ←
          if i <= i2
          then
            let s := alloc.vec.Vec.deref val
            blame.Record.note self.record last s incoming
          else ok self.record
        if setup.plan.timely
        then
          match last with
          | batch.Step.Join =>
            let s := alloc.vec.Vec.deref val
            batch.Member.deal { self with record := r1 } setup identity s
              incoming
          | batch.Step.Deal =>
            let s := alloc.vec.Vec.deref val
            batch.Member.state { self with record := r1 } identity s incoming
          | batch.Step.State =>
            let s := alloc.vec.Vec.deref val
            batch.Member.spread { self with record := r1 } setup identity s
              incoming
          | batch.Step.Spread =>
            let s := alloc.vec.Vec.deref val
            batch.Member.gather { self with record := r1 } setup identity s
              incoming
          | batch.Step.Gather =>
            let s := alloc.vec.Vec.deref val
            batch.Member.decide { self with record := r1 } setup identity s
              incoming
          | batch.Step.Decide =>
            let s := alloc.vec.Vec.deref val
            batch.Member.follow { self with record := r1 } setup identity s
              incoming
          | batch.Step.Reveal =>
            ok (core.result.Result.Err varve.Abort.Order,
              { self with record := r1 })
          | batch.Step.Digits =>
            let s := alloc.vec.Vec.deref val
            batch.Member.spread_keys { self with record := r1 } setup identity
              s incoming
          | batch.Step.SpreadKeys =>
            let s := alloc.vec.Vec.deref val
            batch.Member.gather_keys { self with record := r1 } setup identity
              s incoming
          | batch.Step.GatherKeys =>
            let s := alloc.vec.Vec.deref val
            batch.Member.show { self with record := r1 } setup identity s
              incoming
          | batch.Step.Show =>
            ok (core.result.Result.Err varve.Abort.Order,
              { self with record := r1 })
        else
          let last2 := read_discriminant last
          let i3 ← lift (IScalar.hcast .U8 last2)
          let i4 ← 17#isize + 4#isize
          let i5 ← lift (IScalar.hcast .U8 i4)
          if i3 < i5
          then
            let s := alloc.vec.Vec.deref self.active
            let s1 := alloc.vec.Vec.deref val
            let b1 ← batch.lacking s last s1
            if b1
            then
              batch.Member.wait { self with record := r1 } setup identity
                incoming
            else
              match last with
              | batch.Step.Join =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.deal { self with record := r1 } setup identity s2
                  incoming
              | batch.Step.Deal =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.state { self with record := r1 } identity s2
                  incoming
              | batch.Step.State =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.spread { self with record := r1 } setup identity
                  s2 incoming
              | batch.Step.Spread =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.gather { self with record := r1 } setup identity
                  s2 incoming
              | batch.Step.Gather =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.decide { self with record := r1 } setup identity
                  s2 incoming
              | batch.Step.Decide =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.follow { self with record := r1 } setup identity
                  s2 incoming
              | batch.Step.Reveal =>
                ok (core.result.Result.Err varve.Abort.Order,
                  { self with record := r1 })
              | batch.Step.Digits =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.spread_keys { self with record := r1 } setup
                  identity s2 incoming
              | batch.Step.SpreadKeys =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.gather_keys { self with record := r1 } setup
                  identity s2 incoming
              | batch.Step.GatherKeys =>
                let s2 := alloc.vec.Vec.deref val
                batch.Member.show { self with record := r1 } setup identity s2
                  incoming
              | batch.Step.Show =>
                ok (core.result.Result.Err varve.Abort.Order,
                  { self with record := r1 })
          else
            match last with
            | batch.Step.Join =>
              let s := alloc.vec.Vec.deref val
              batch.Member.deal { self with record := r1 } setup identity s
                incoming
            | batch.Step.Deal =>
              let s := alloc.vec.Vec.deref val
              batch.Member.state { self with record := r1 } identity s incoming
            | batch.Step.State =>
              let s := alloc.vec.Vec.deref val
              batch.Member.spread { self with record := r1 } setup identity s
                incoming
            | batch.Step.Spread =>
              let s := alloc.vec.Vec.deref val
              batch.Member.gather { self with record := r1 } setup identity s
                incoming
            | batch.Step.Gather =>
              let s := alloc.vec.Vec.deref val
              batch.Member.decide { self with record := r1 } setup identity s
                incoming
            | batch.Step.Decide =>
              let s := alloc.vec.Vec.deref val
              batch.Member.follow { self with record := r1 } setup identity s
                incoming
            | batch.Step.Reveal =>
              ok (core.result.Result.Err varve.Abort.Order,
                { self with record := r1 })
            | batch.Step.Digits =>
              let s := alloc.vec.Vec.deref val
              batch.Member.spread_keys { self with record := r1 } setup
                identity s incoming
            | batch.Step.SpreadKeys =>
              let s := alloc.vec.Vec.deref val
              batch.Member.gather_keys { self with record := r1 } setup
                identity s incoming
            | batch.Step.GatherKeys =>
              let s := alloc.vec.Vec.deref val
              batch.Member.show { self with record := r1 } setup identity s
                incoming
            | batch.Step.Show =>
              ok (core.result.Result.Err varve.Abort.Order,
                { self with record := r1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame varve.Abort) residual
        ok (r1, self)

/-- [varve_keys::batch::{varve_keys::batch::Member}::early]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.early
  (self : batch.Member) (setup : varve.setup.Setup) (incoming : Slice Std.U8) :
  Result Bool
  := do
  match self.last with
  | none => ok false
  | some last =>
    if setup.plan.timely
    then
      let b ← batch.Step.Insts.CoreCmpPartialEqStep.eq last batch.Step.Decide
      if b
      then ok false
      else
        let b1 ←
          batch.Step.Insts.CoreCmpPartialEqStep.eq last batch.Step.Reveal
        if b1
        then ok false
        else
          let b2 ←
            batch.Step.Insts.CoreCmpPartialEqStep.eq last batch.Step.Show
          if b2
          then ok false
          else
            let r ← batch.Member.read self setup self.context last incoming
            let r1 ←
              batch.Member.read self setup self.base batch.Step.Decide incoming
            match r with
            | core.result.Result.Ok posts =>
              match r1 with
              | core.result.Result.Ok voids =>
                let s := alloc.vec.Vec.deref posts
                let o ← varve.log.by s self.me
                let b3 := core.option.Option.is_none o
                if b3
                then
                  let s1 := alloc.vec.Vec.deref voids
                  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                  let i ← varve.log.count s1 incoming s2
                  ok (i < setup.t)
                else ok false
              | core.result.Result.Err _ => ok false
            | core.result.Result.Err _ => ok false
    else ok false

/-- [varve_keys::batch::{varve_keys::batch::Member}::round]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.round
  (self : batch.Member) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) varve.Abort) ×
    batch.Member)
  := do
  let _ ← varve.wire.wipe_stack
  let b ← batch.Member.early self setup incoming
  if b
  then ok (core.result.Result.Err varve.Abort.TooFew, self)
  else batch.Member.step self setup identity incoming

/-- [varve_keys::blame::{varve_keys::blame::Record}::holds]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.Record.holds_loop.body
  (self : blame.Record) (step : batch.Step) (posts : Slice varve.log.Post)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then
      let p ← Slice.index_usize posts i
      let o1 ← blame.Record.find self step p.sender
      let all1 := core.option.Option.is_some o1
      ok (cont (iter1, all1))
    else ok (cont (iter1, false))

/-- [varve_keys::blame::{varve_keys::blame::Record}::holds]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.Record.holds_loop
  (iter : core.ops.range.Range Std.Usize) (self : blame.Record)
  (step : batch.Step) (posts : Slice varve.log.Post) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => blame.Record.holds_loop.body self step posts iter1
      all1)
    (iter, all)

/-- [varve_keys::blame::{varve_keys::blame::Record}::holds]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Record.holds
  (self : blame.Record) (step : batch.Step) (posts : Slice varve.log.Post) :
  Result Bool
  := do
  let i := Slice.len posts
  blame.Record.holds_loop { start := 0#usize, «end» := i } self step posts true

/-- [varve_keys::batch::{varve_keys::batch::Member}::note]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.note
  (self : batch.Member) (setup : varve.setup.Setup)
  (context : Array Std.U8 48#usize) (step : batch.Step)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result Unit varve.Abort) × batch.Member)
  := do
  let r ← batch.Member.read self setup context step incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if setup.plan.timely
    then
      let step1 := read_discriminant step
      let i ← lift (IScalar.hcast .U8 step1)
      let i1 ← 17#isize + 4#isize
      let i2 ← lift (IScalar.hcast .U8 i1)
      if i >= i2
      then
        let s := alloc.vec.Vec.deref val
        let r1 ← blame.Record.note self.record step s incoming
        ok (core.result.Result.Ok (), { self with record := r1 })
      else
        let s := alloc.vec.Vec.deref val
        let b ← blame.Record.holds self.record step s
        if b
        then
          let s1 := alloc.vec.Vec.deref val
          let r1 ← blame.Record.note self.record step s1 incoming
          ok (core.result.Result.Ok (), { self with record := r1 })
        else ok (core.result.Result.Ok (), self)
    else
      let s := alloc.vec.Vec.deref val
      let r1 ← blame.Record.note self.record step s incoming
      ok (core.result.Result.Ok (), { self with record := r1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame varve.Abort) residual
    ok (r1, self)

/-- [varve_keys::blame::{varve_keys::blame::Record}::counted]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.Record.counted_loop.body
  (v : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (self : blame.Record) (list : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Record ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
    let o1 ← blame.Record.find self batch.Step.Deal i
    match o1 with
    | none => ok (cont (iter1, self, list))
    | some «at» =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
      let i2 ← lift (UScalar.cast .U8 i1)
      let list1 ← alloc.vec.Vec.push list i2
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
          self «at»
      let s1 ← lift (Array.to_slice s.id)
      let list2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list1 s1
      ok (cont (iter1, self, list2))

/-- [varve_keys::blame::{varve_keys::blame::Record}::counted]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.Record.counted_loop
  (iter : core.ops.range.Range Std.Usize) (self : blame.Record)
  (v : alloc.vec.Vec Std.U16) (list : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, self1, list1) => blame.Record.counted_loop.body v iter1 self1
      list1)
    (iter, self, list)

/-- [varve_keys::blame::{varve_keys::blame::Record}::counted]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Record.counted
  (self : blame.Record) (frame : varve.deal.Frame) :
  Result (Array Std.U8 48#usize)
  := do
  let i := alloc.vec.Vec.len frame.members
  let list ←
    blame.Record.counted_loop { start := 0#usize, «end» := i } self
      frame.members (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref list
  varve.hash.counted frame.run s

/-- [varve_keys::batch::{varve_keys::batch::Member}::catch_up]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.catch_up
  (self : batch.Member) (setup : varve.setup.Setup) (incoming : Slice Std.U8) :
  Result ((core.result.Result Unit varve.Abort) × batch.Member)
  := do
  let (r, self1) ←
    batch.Member.note self setup self.base batch.Step.Join incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self2) ←
      batch.Member.note self1 setup self1.base batch.Step.Decide incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b := core.option.Option.is_none self2.frame
      if b
      then
        let r2 ←
          batch.Member.read self2 setup self2.base batch.Step.Join incoming
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref val
          let frame ← varve.count.frame setup.n self2.base 0#usize s incoming
          if setup.plan.timely
          then ok (core.result.Result.Ok (), self2)
          else
            let b1 ←
              alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU16
                frame.members self2.active
            if b1
            then ok (core.result.Result.Ok (), self2)
            else
              let frame1 ← batch.sharings setup frame
              let o ← core.option.Option.as_ref (some frame1)
              let r3 ← batch.need o
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let (r4, self3) ←
                  batch.Member.note { self2 with frame := (some frame1) } setup
                    val1.run batch.Step.Deal incoming
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let (r5, self4) ←
                    batch.Member.note self3 setup val1.run batch.Step.State
                      incoming
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let o1 ← core.option.Option.as_ref self4.frame
                    let r6 ← batch.need o1
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      let counted ← blame.Record.counted self4.record val2
                      let (r7, self5) ←
                        batch.Member.note self4 setup counted batch.Step.Spread
                          incoming
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        batch.Member.note self5 setup counted batch.Step.Gather
                          incoming
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r8 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame varve.Abort) residual
                        ok (r8, self5)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r7 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame varve.Abort) residual
                      ok (r7, self4)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r6 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame varve.Abort) residual
                    ok (r6, self4)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r5 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame varve.Abort) residual
                  ok (r5, self3)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame varve.Abort) residual
                ok (r4, { self2 with frame := (some frame1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame varve.Abort) residual
          ok (r3, self2)
      else
        let o ← core.option.Option.as_ref self2.frame
        let r2 ← batch.need o
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r3, self3) ←
            batch.Member.note self2 setup val.run batch.Step.Deal incoming
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r4, self4) ←
              batch.Member.note self3 setup val.run batch.Step.State incoming
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let o1 ← core.option.Option.as_ref self4.frame
              let r5 ← batch.need o1
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let counted ← blame.Record.counted self4.record val1
                let (r6, self5) ←
                  batch.Member.note self4 setup counted batch.Step.Spread
                    incoming
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  batch.Member.note self5 setup counted batch.Step.Gather
                    incoming
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r7 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame varve.Abort) residual
                  ok (r7, self5)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame varve.Abort) residual
                ok (r6, self4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame varve.Abort) residual
              ok (r5, self4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame varve.Abort) residual
            ok (r4, self3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame varve.Abort) residual
          ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame varve.Abort) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame varve.Abort) residual
    ok (r1, self1)

/-- [varve_keys::batch::{varve_keys::batch::Member}::keys]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.impl.keys
  (self : batch.Member) : Result (Option key.Keys) := do
  ok self.keys

/-- [varve_keys::blame::{varve_keys::blame::Found}::miss]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Found.miss
  (self : blame.Found) (j : Std.U16) : Result blame.Found := do
  let s := alloc.vec.Vec.deref self.silent
  let o ← varve.setup.place s j
  let b := core.option.Option.is_none o
  if b
  then let v ← alloc.vec.Vec.push self.silent j
       ok { self with silent := v }
  else ok self

/-- [varve_keys::blame::{varve_keys::blame::Found}::lack]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Found.lack
  (self : blame.Found) (j : Std.U16) : Result blame.Found := do
  let self1 ← blame.Found.miss self j
  let v ← alloc.vec.Vec.push self1.absent j
  ok { self1 with absent := v }

/-- [varve_keys::blame::{varve_keys::blame::Found}::name]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Found.name
  (self : blame.Found) (j : Std.U16) : Result blame.Found := do
  let s := alloc.vec.Vec.deref self.named
  let o ← varve.setup.place s j
  let b := core.option.Option.is_none o
  if b
  then let v ← alloc.vec.Vec.push self.named j
       ok { self with named := v }
  else ok self

/-- [varve_keys::blame::result]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.result_loop.body
  (frame : varve.deal.Frame) (r : Std.U16)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U16))) ((alloc.vec.Vec
    Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some m =>
    let v2 ← Slice.index_usize parts m
    let i1 ← lift (UScalar.cast .Usize r)
    let i2 ← i1 - 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v2 i2
    let s := alloc.vec.Vec.deref v3
    let o1 ← varve.field.unpack s i
    match o1 with
    | none => ok (cont (iter1, v, v1))
    | some row =>
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members m
      let v4 ← alloc.vec.Vec.push v i3
      let v5 ← alloc.vec.Vec.push v1 row
      ok (cont (iter1, v4, v5))

/-- [varve_keys::blame::result]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.result_loop
  (iter : core.ops.range.Range Std.Usize) (frame : varve.deal.Frame)
  (r : Std.U16) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, v2, v3) => blame.result_loop.body frame r parts i iter1 v2 v3)
    (iter, v, v1)

/-- [varve_keys::blame::result]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.result
  (setup : varve.setup.Setup) (frame : varve.deal.Frame)
  (record : blame.Record) (r : Std.U16)
  (parts : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (read : Array Std.U8 48#usize) (found : blame.Found) :
  Result blame.Found
  := do
  let i ← batch.width setup
  let i1 := Slice.len parts
  let (v, v1) ←
    blame.result_loop { start := 0#usize, «end» := i1 } frame r parts
      (alloc.vec.Vec.new Std.U16) (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)) i
  let i2 ← 2#usize * setup.f
  let i3 := Slice.len parts
  let o ← varve.open.Points.open { xs := v, rows := v1, len := i } i2 i3
  let o1 ← blame.Record.find record batch.Step.Gather r
  match o with
  | none => blame.Found.lack found r
  | some values =>
    match o1 with
    | none => blame.Found.lack found r
    | some «at» =>
      let s := alloc.vec.Vec.deref values
      let values1 ← varve.open.packed s
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
          record «at»
      let i4 := alloc.vec.Vec.len s1.body
      if i4 < varve.wire.DIGEST
      then blame.Found.miss found r
      else
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) s1.body { «end» := varve.wire.DIGEST }
        let s3 ← lift (Array.to_slice read)
        let b ← varve.wire.same s2 s3
        if b
        then
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) s1.body { start := varve.wire.DIGEST }
          let s5 := alloc.vec.Vec.deref values1
          let b1 ← varve.wire.same s4 s5
          if b1
          then ok found
          else blame.Found.name found r
        else blame.Found.miss found r

/-- [varve_keys::blame::copied]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.copied_loop.body
  (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let z ← Slice.index_usize shares k
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU16 s
    let z1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v1
    let out1 ← alloc.vec.Vec.push out z1
    ok (cont (iter1, out1))

/-- [varve_keys::blame::copied]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.copied_loop
  (iter : core.ops.range.Range Std.Usize)
  (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, out1) => blame.copied_loop.body shares iter1 out1)
    (iter, out)

/-- [varve_keys::blame::copied]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.copied
  (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  let i := Slice.len shares
  blame.copied_loop { start := 0#usize, «end» := i } shares (alloc.vec.Vec.new
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))

/-- [varve_keys::blame::receive]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.receive
  (frame : varve.deal.Frame) (dealer : Std.U16) (j : Std.U16)
  (dk : Slice Std.U8) (made : blame.True) :
  Result (Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let s := alloc.vec.Vec.deref made.dealt.body
  let o ← varve.deal.Frame.sums frame s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref made.digests
    let s2 := alloc.vec.Vec.deref val
    let i ← lift (UScalar.cast .Usize j)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) made.dealt.parts i1
    let s3 := alloc.vec.Vec.deref v
    varve.deal.Frame.receive frame dealer j s1 s2 dk s3
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16))) residual

/-- [varve_keys::blame::spread]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.spread_loop.body
  (frame : varve.deal.Frame) («at» : Std.Usize) (dealt : Slice blame.True)
  (dk : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  Std.U16)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))))
    (varve.deal.Frame × (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (frame, shares))
  | some m =>
    if m = «at»
    then
      let t ← Slice.index_usize dealt m
      let s := alloc.vec.Vec.deref t.dealt.own
      let v ← blame.copied s
      let shares1 ← alloc.vec.Vec.push shares v
      ok (cont (iter1, shares1))
    else
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members m
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members «at»
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) dk
      let s := alloc.vec.Vec.deref v
      let t ← Slice.index_usize dealt m
      let o1 ← blame.receive frame i i1 s t
      match o1 with
      | none => ok (cont (iter1, shares))
      | some points =>
        let shares1 ← alloc.vec.Vec.push shares points
        ok (cont (iter1, shares1))

/-- [varve_keys::blame::spread]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.spread_loop
  (iter : core.ops.range.Range Std.Usize) (frame : varve.deal.Frame)
  («at» : Std.Usize) (dealt : Slice blame.True)
  (dk : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (shares : alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
  Std.U16)))) :
  Result (varve.deal.Frame × (alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16)))))
  := do
  loop
    (fun (iter1, shares1) => blame.spread_loop.body frame «at» dealt dk iter1
      shares1)
    (iter, shares)

/-- [varve_keys::blame::spread]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.spread
  (setup : varve.setup.Setup) (frame : varve.deal.Frame) («at» : Std.Usize)
  (seed : varve.source.Source) (dealt : Slice blame.True) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let z ← varve.count.kem_seed seed
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let dk ← varve.ext.kem_expanded a
  let i := Slice.len dealt
  let (frame1, shares) ←
    blame.spread_loop { start := 0#usize, «end» := i } frame «at» dealt dk
      (alloc.vec.Vec.new (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
      Std.U16))))
  let i1 := alloc.vec.Vec.len shares
  let i2 := Slice.len dealt
  if i1 < i2
  then ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  else
    let (s, _) ← lift (alloc.vec.Vec.deref_mut shares)
    let ((_, v), _) ← batch.squares setup frame1 s
    ok v

/-- [varve_keys::blame::{varve_keys::blame::Found}::compare]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Found.compare
  (self : blame.Found) (record : blame.Record) (step : batch.Step)
  (j : Std.U16) (id : Array Std.U8 48#usize) :
  Result blame.Found
  := do
  let o ← blame.Record.find record step j
  match o with
  | none => blame.Found.lack self j
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
        record i
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.id id
    if b
    then blame.Found.name self j
    else ok self

/-- [varve_keys::blame::{varve_keys::blame::Found}::any]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Found.any (self : blame.Found) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.named
  if b
  then let b1 ← alloc.vec.Vec.is_empty Global self.silent
       ok (¬ b1)
  else ok true

/-- [varve_keys::blame::squares]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.squares_loop0.body
  (setup : varve.setup.Setup) (frame : varve.deal.Frame)
  (counted : Array Std.U8 48#usize) (seeds : Slice varve.source.Source)
  (dealt : Slice blame.True) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (read : alloc.vec.Vec Std.U8) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec Std.U8) × Bool)
    (varve.deal.Frame × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (frame, parts, read, whole))
  | some m =>
    let s ← Slice.index_usize seeds m
    let made ← blame.spread setup frame m s dealt
    let whole1 : Bool ←
      if whole
      then do
           let b ← alloc.vec.Vec.is_empty Global made
           ok (¬ b)
      else ok false
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        frame.members m
    let i1 ← 17#isize + 3#isize
    let i2 ← lift (IScalar.hcast .U8 i1)
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let s2 := alloc.vec.Vec.deref made
    let a ← varve.log.id_of counted i i2 s1 s2
    let s3 ← lift (Array.to_slice a)
    let read1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 read s3
    let parts1 ← alloc.vec.Vec.push parts made
    ok (cont (iter1, parts1, read1, whole1))

/-- [varve_keys::blame::squares]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.squares_loop0
  (iter : core.ops.range.Range Std.Usize) (setup : varve.setup.Setup)
  (frame : varve.deal.Frame) (counted : Array Std.U8 48#usize)
  (seeds : Slice varve.source.Source) (dealt : Slice blame.True)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (read : alloc.vec.Vec Std.U8) (whole : Bool) :
  Result (varve.deal.Frame × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, parts1, read1, whole1) => blame.squares_loop0.body setup frame
      counted seeds dealt iter1 parts1 read1 whole1)
    (iter, parts, read, whole)

/-- [varve_keys::blame::squares]: loop body 1:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.squares_loop1.body
  (frame : varve.deal.Frame) (record : blame.Record)
  (read : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : blame.Found) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Found × Bool)
    (varve.deal.Frame × blame.Found × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (frame, found, whole))
  | some m =>
    if whole
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members m
      let s := alloc.vec.Vec.deref read
      let i1 ← varve.wire.DIGEST * m
      let a ← varve.wire.digest_at s i1
      let found1 ← blame.Found.compare found record batch.Step.Spread i a
      ok (cont (iter1, found1, true))
    else ok (cont (iter1, found, false))

/-- [varve_keys::blame::squares]: loop 1:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.squares_loop1
  (iter : core.ops.range.Range Std.Usize) (frame : varve.deal.Frame)
  (record : blame.Record) (found : blame.Found) (read : alloc.vec.Vec Std.U8)
  (whole : Bool) :
  Result (varve.deal.Frame × blame.Found × Bool)
  := do
  loop
    (fun (iter1, found1, whole1) => blame.squares_loop1.body frame record read
      iter1 found1 whole1)
    (iter, found, whole)

/-- [varve_keys::blame::squares]: loop body 2:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.squares_loop2.body
  (setup : varve.setup.Setup) (frame : varve.deal.Frame)
  (record : blame.Record)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (read : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : blame.Found) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Found)
    blame.Found)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        frame.members m
    let s := alloc.vec.Vec.deref parts
    let s1 := alloc.vec.Vec.deref read
    let a ← hash.read s1
    let found1 ← blame.result setup frame record i s a found
    ok (cont (iter1, found1))

/-- [varve_keys::blame::squares]: loop 2:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.squares_loop2
  (iter : core.ops.range.Range Std.Usize) (setup : varve.setup.Setup)
  (frame : varve.deal.Frame) (record : blame.Record) (found : blame.Found)
  (parts : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (read : alloc.vec.Vec Std.U8) :
  Result blame.Found
  := do
  loop
    (fun (iter1, found1) => blame.squares_loop2.body setup frame record parts
      read iter1 found1)
    (iter, found)

/-- [varve_keys::blame::squares]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.squares
  (setup : varve.setup.Setup) (frame : varve.deal.Frame)
  (counted : Array Std.U8 48#usize) (record : blame.Record)
  (seeds : Slice varve.source.Source) (dealt : Slice blame.True)
  (found : blame.Found) :
  Result blame.Found
  := do
  let i := Slice.len seeds
  let (frame1, parts, read, whole) ←
    blame.squares_loop0 { start := 0#usize, «end» := i } setup frame counted
      seeds dealt (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (alloc.vec.Vec.new Std.U8) true
  let i1 := Slice.len seeds
  let (frame2, found1, whole1) ←
    blame.squares_loop1 { start := 0#usize, «end» := i1 } frame1 record found
      read whole
  if whole1
  then
    let b ← blame.Found.any found1
    if b
    then ok found1
    else
      let i2 := Slice.len seeds
      blame.squares_loop2 { start := 0#usize, «end» := i2 } setup frame2 record
        found1 parts read
  else ok found1

/-- [varve_keys::blame::with_digests]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.with_digests_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digests)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let s := alloc.vec.Vec.deref v1
    let a ← varve.log.part_digest s
    let digests1 ← alloc.vec.Vec.push digests a
    ok (cont (iter1, digests1))

/-- [varve_keys::blame::with_digests]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.with_digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (digests : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, digests1) => blame.with_digests_loop.body v iter1 digests1)
    (iter, digests)

/-- [varve_keys::blame::with_digests]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.with_digests (dealt : varve.deal.Dealt) : Result blame.True := do
  let i := alloc.vec.Vec.len dealt.parts
  let digests ←
    blame.with_digests_loop { start := 0#usize, «end» := i } dealt.parts
      (alloc.vec.Vec.new (Array Std.U8 48#usize))
  ok { dealt, digests }

/-- [varve_keys::blame::dealings]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.dealings_loop.body
  (frame : varve.deal.Frame) (record : blame.Record)
  (seeds : Slice varve.source.Source) (iter : core.ops.range.Range Std.Usize)
  (found : blame.Found) (dealt : alloc.vec.Vec blame.True)
  (ids : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Found ×
    (alloc.vec.Vec blame.True) × (alloc.vec.Vec (Array Std.U8 48#usize)))
    (blame.Found × (alloc.vec.Vec blame.True) × (alloc.vec.Vec (Array Std.U8
    48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, dealt, ids))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        frame.members m
    let s ← Slice.index_usize seeds m
    let o1 ← batch.deal frame i s
    match o1 with
    | none => ok (cont (iter1, found, dealt, ids))
    | some made =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members m
      let i2 ← 17#isize + 1#isize
      let i3 ← lift (IScalar.hcast .U8 i2)
      let s1 := alloc.vec.Vec.deref made.body
      let s2 := alloc.vec.Vec.deref made.parts
      let id ← varve.log.id_of frame.run i1 i3 s1 s2
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members m
      let found1 ← blame.Found.compare found record batch.Step.Deal i4 id
      let ids1 ← alloc.vec.Vec.push ids id
      let t ← blame.with_digests made
      let dealt1 ← alloc.vec.Vec.push dealt t
      ok (cont (iter1, found1, dealt1, ids1))

/-- [varve_keys::blame::dealings]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.dealings_loop
  (iter : core.ops.range.Range Std.Usize) (frame : varve.deal.Frame)
  (record : blame.Record) (seeds : Slice varve.source.Source)
  (found : blame.Found) (dealt : alloc.vec.Vec blame.True)
  (ids : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (blame.Found × (alloc.vec.Vec blame.True) × (alloc.vec.Vec (Array
    Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, found1, dealt1, ids1) => blame.dealings_loop.body frame record
      seeds iter1 found1 dealt1 ids1)
    (iter, found, dealt, ids)

/-- [varve_keys::blame::dealings]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.dealings
  (frame : varve.deal.Frame) (record : blame.Record)
  (seeds : Slice varve.source.Source) (found : blame.Found) :
  Result (((alloc.vec.Vec blame.True) × (alloc.vec.Vec (Array Std.U8
    48#usize))) × blame.Found)
  := do
  let i := Slice.len seeds
  let (found1, dealt, ids) ←
    blame.dealings_loop { start := 0#usize, «end» := i } frame record seeds
      found (alloc.vec.Vec.new blame.True) (alloc.vec.Vec.new (Array Std.U8
      48#usize))
  ok ((dealt, ids), found1)

/-- [varve_keys::blame::statement]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.statement_loop.body
  (frame : varve.deal.Frame) (j : Std.U16) (dealt : Slice blame.True)
  (ids : Slice (Array Std.U8 48#usize)) («at» : Std.Usize)
  (dk : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (record : blame.Record)
  (found : blame.Found) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Record ×
    blame.Found) blame.Found)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some m =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
        record «at»
    let s1 := alloc.vec.Vec.deref s.body
    let a ← Slice.index_usize ids m
    let said ← varve.count.verdict frame s1 m a
    if said = varve.count.COMPLAINT
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          frame.members m
      if i = j
      then
        let found1 ← blame.Found.name found j
        ok (cont (iter1, record, found1))
      else
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
            frame.members m
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) dk
        let s2 := alloc.vec.Vec.deref v
        let t ← Slice.index_usize dealt m
        let o1 ← blame.receive frame i1 j s2 t
        let b := core.option.Option.is_some o1
        if b
        then
          let found1 ← blame.Found.name found j
          ok (cont (iter1, record, found1))
        else ok (cont (iter1, record, found))
    else
      if said != varve.count.GOOD
      then
        let found1 ← blame.Found.miss found j
        ok (cont (iter1, record, found1))
      else ok (cont (iter1, record, found))

/-- [varve_keys::blame::statement]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.statement_loop
  (iter : core.ops.range.Range Std.Usize) (frame : varve.deal.Frame)
  (record : blame.Record) (j : Std.U16) (dealt : Slice blame.True)
  (ids : Slice (Array Std.U8 48#usize)) (found : blame.Found)
  («at» : Std.Usize) (dk : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result blame.Found
  := do
  loop
    (fun (iter1, record1, found1) => blame.statement_loop.body frame j dealt
      ids «at» dk iter1 record1 found1)
    (iter, record, found)

/-- [varve_keys::blame::statement]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.statement
  (frame : varve.deal.Frame) (record : blame.Record) (j : Std.U16)
  (seed : varve.source.Source) (dealt : Slice blame.True)
  (ids : Slice (Array Std.U8 48#usize)) (found : blame.Found) :
  Result blame.Found
  := do
  let o ← blame.Record.find record batch.Step.State j
  match o with
  | none => blame.Found.lack found j
  | some «at» =>
    let z ← varve.count.kem_seed seed
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let dk ← varve.ext.kem_expanded a
    let i := Slice.len ids
    blame.statement_loop { start := 0#usize, «end» := i } frame record j dealt
      ids found «at» dk

/-- [varve_keys::blame::seed]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.seed
  (base : Array Std.U8 48#usize) (j : Std.U16) (record : blame.Record)
  (posts : Slice varve.log.Post) (incoming : Slice Std.U8)
  (found : blame.Found) :
  Result (varve.source.Source × blame.Found)
  := do
  let seed := Array.repeat 32#usize 0#u8
  let o ← blame.Record.find record batch.Step.Join j
  let (record1, found1) ←
    match o with
    | none => ok (record, found)
    | some «at» =>
      do
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
          record «at»
      let s1 := alloc.vec.Vec.deref s.body
      let b ← varve.ext.kem_key_valid s1
      let f ← if b
              then ok found
              else blame.Found.name found j
      ok (record, f)
  let o1 ← varve.log.by posts j
  let (found2, seed1) ←
    match o1 with
    | none => do
              let found3 ← blame.Found.lack found1 j
              ok (found3, seed)
    | some i =>
      do
      let p ← Slice.index_usize posts i
      let p1 ← Slice.index_usize posts i
      let body ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := p.body.from, «end» := p1.body.to }
      let i1 := Slice.len body
      let seed2 ←
        if i1 = 32#usize
        then
          do
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
          let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s body
          ok (to_slice_mut_back s1)
        else ok seed
      let s ← varve.source.Source.new seed2 j base
      let z ← varve.count.kem_seed s
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let key1 ← varve.ext.kem_key a
      let p2 ← Slice.index_usize posts i
      let found3 ← if p2.twice
                   then blame.Found.name found1 j
                   else ok found1
      let i2 ← 17#isize + 0#isize
      let i3 ← lift (IScalar.hcast .U8 i2)
      let s1 := alloc.vec.Vec.deref key1
      let s2 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      let a1 ← varve.log.id_of base j i3 s1 s2
      let found4 ← blame.Found.compare found3 record1 batch.Step.Join j a1
      ok (found4, seed2)
  let s ← varve.source.Source.new seed1 j base
  ok (s, found2)

/-- [varve_keys::blame::replay]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.replay_loop0.body
  (v : alloc.vec.Vec blame.Seen) (iter : core.ops.range.Range Std.Usize)
  (found : blame.Found) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Found)
    blame.Found)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen) v
        i
    if s.twice
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice blame.Seen)
          v i
      let found1 ← blame.Found.name found s1.sender
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [varve_keys::blame::replay]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.replay_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec blame.Seen)
  (found : blame.Found) :
  Result blame.Found
  := do
  loop
    (fun (iter1, found1) => blame.replay_loop0.body v iter1 found1)
    (iter, found)

/-- [varve_keys::blame::replay]: loop body 1:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.replay_loop1.body
  (base : Array Std.U8 48#usize) (active : Slice Std.U16)
  (v : alloc.vec.Vec blame.Seen) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : blame.Found) (seeds : alloc.vec.Vec varve.source.Source) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Found ×
    (alloc.vec.Vec varve.source.Source)) (blame.Found × (alloc.vec.Vec
    varve.source.Source)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, seeds))
  | some m =>
    let i ← Slice.index_usize active m
    let (s, found1) ← blame.seed base i v posts incoming found
    let seeds1 ← alloc.vec.Vec.push seeds s
    ok (cont (iter1, found1, seeds1))

/-- [varve_keys::blame::replay]: loop 1:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.replay_loop1
  (iter : core.ops.range.Range Std.Usize) (base : Array Std.U8 48#usize)
  (active : Slice Std.U16) (v : alloc.vec.Vec blame.Seen)
  (posts : Slice varve.log.Post) (incoming : Slice Std.U8)
  (found : blame.Found) (seeds : alloc.vec.Vec varve.source.Source) :
  Result (blame.Found × (alloc.vec.Vec varve.source.Source))
  := do
  loop
    (fun (iter1, found1, seeds1) => blame.replay_loop1.body base active v posts
      incoming iter1 found1 seeds1)
    (iter, found, seeds)

/-- [varve_keys::blame::replay]: loop body 2:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.replay_loop2.body
  (v : alloc.vec.Vec blame.Seen) (seeds : alloc.vec.Vec varve.source.Source)
  (frame : varve.deal.Frame) (dealt : alloc.vec.Vec blame.True)
  (ids : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (found : blame.Found) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × blame.Found)
    (blame.Found × varve.deal.Frame))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, frame))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        frame.members m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        varve.source.Source) seeds m
    let s1 := alloc.vec.Vec.deref dealt
    let s2 := alloc.vec.Vec.deref ids
    let found1 ← blame.statement frame v i s s1 s2 found
    ok (cont (iter1, found1))

/-- [varve_keys::blame::replay]: loop 2:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.replay_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec blame.Seen)
  (found : blame.Found) (seeds : alloc.vec.Vec varve.source.Source)
  (frame : varve.deal.Frame) (dealt : alloc.vec.Vec blame.True)
  (ids : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (blame.Found × varve.deal.Frame)
  := do
  loop
    (fun (iter1, found1) => blame.replay_loop2.body v seeds frame dealt ids
      iter1 found1)
    (iter, found)

/-- [varve_keys::blame::replay]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.replay
  (setup : varve.setup.Setup) (base : Array Std.U8 48#usize)
  (active : Slice Std.U16) (frame : Option varve.deal.Frame)
  (record : blame.Record) (posts : Slice varve.log.Post)
  (incoming : Slice Std.U8) :
  Result blame.Found
  := do
  let i := alloc.vec.Vec.len record
  let found ←
    blame.replay_loop0 { start := 0#usize, «end» := i } record
      {
        named := (alloc.vec.Vec.new Std.U16),
        silent := (alloc.vec.Vec.new Std.U16),
        absent := (alloc.vec.Vec.new Std.U16)
      }
  let i1 := Slice.len active
  let (found1, seeds) ←
    blame.replay_loop1 { start := 0#usize, «end» := i1 } base active record
      posts incoming found (alloc.vec.Vec.new varve.source.Source)
  match frame with
  | none => ok found1
  | some frame1 =>
    let b ← blame.Found.any found1
    if b
    then ok found1
    else
      let s := alloc.vec.Vec.deref seeds
      let ((dealt, ids), found2) ← blame.dealings frame1 record s found1
      let b1 ← blame.Found.any found2
      if b1
      then ok found2
      else
        let i2 := alloc.vec.Vec.len dealt
        let i3 := alloc.vec.Vec.len seeds
        if i2 < i3
        then ok found2
        else
          let i4 := alloc.vec.Vec.len seeds
          let (found3, frame2) ←
            blame.replay_loop2 { start := 0#usize, «end» := i4 } record found2
              seeds frame1 dealt ids
          let b2 ← blame.Found.any found3
          if b2
          then ok found3
          else
            let a ← blame.Record.counted record frame2
            let s1 := alloc.vec.Vec.deref seeds
            let s2 := alloc.vec.Vec.deref dealt
            blame.squares setup frame2 a record s1 s2 found3

/-- [varve_keys::blame::{varve_keys::blame::Found}::open]: loop body 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop_body]
def _root_.varve_keys.blame.Found.open_loop.body
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    if any
    then ok (cont (iter1, true))
    else
      let s := alloc.vec.Vec.deref v
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1
          i
      let o1 ← varve.setup.place s i1
      let any1 := core.option.Option.is_none o1
      ok (cont (iter1, any1))

/-- [varve_keys::blame::{varve_keys::blame::Found}::open]: loop 0:
    Source: 'varve-keys/src/blame.rs' -/
@[rust_loop]
def _root_.varve_keys.blame.Found.open_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec Std.U16) (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => blame.Found.open_loop.body v v1 iter1 any1)
    (iter, any)

/-- [varve_keys::blame::{varve_keys::blame::Found}::open]:
    Source: 'varve-keys/src/blame.rs' -/
def _root_.varve_keys.blame.Found.open (self : blame.Found) : Result Bool := do
  let i := alloc.vec.Vec.len self.absent
  blame.Found.open_loop { start := 0#usize, «end» := i } self.named self.absent
    false

/-- [varve_keys::batch::{varve_keys::batch::Member}::blame]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.blame
  (self : batch.Member) (setup : varve.setup.Setup) (incoming : Slice Std.U8) :
  Result ((core.result.Result batch.End varve.Abort) × batch.Member)
  := do
  let (r, self1) ← batch.Member.catch_up self setup incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      batch.Member.read self1 setup self1.base batch.Step.Reveal incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self1.active
      let s1 := alloc.vec.Vec.deref val
      let found ←
        blame.replay setup self1.base s self1.frame self1.record s1 incoming
      if setup.plan.timely
      then
        let c ← varve.session.Carry.spent
        let (carry, c1) := core.mem.replace self1.carry c
        let s2 ← varve.session.Carry.impl.faulty carry
        let faulty ← alloc.slice.Slice.to_vec core.clone.CloneU16 s2
        let s3 := alloc.vec.Vec.deref found.named
        let faulty1 ← batch.add_new faulty s3
        let s4 := alloc.vec.Vec.deref found.silent
        let faulty2 ← batch.add_new faulty1 s4
        let carry1 ← varve.session.Carry.next carry faulty2
        let s5 ← varve.source.Source.spent
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U16)
        ok (core.result.Result.Ok (batch.End.Void found.named found.silent
          carry1),
          {
            self1
              with
              last := (some batch.Step.Show),
              seed := s5,
              own :=
                (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U16))),
              held := (alloc.vec.Vec.new varve.count.Held),
              values := z,
              carry := c1,
              signer := none
          })
      else
        let b ← blame.Found.open found
        if b
        then ok (core.result.Result.Err varve.Abort.TooFew, self1)
        else
          let c ← varve.session.Carry.spent
          let (carry, c1) := core.mem.replace self1.carry c
          let s2 ← varve.session.Carry.impl.faulty carry
          let faulty ← alloc.slice.Slice.to_vec core.clone.CloneU16 s2
          let s3 := alloc.vec.Vec.deref found.named
          let faulty1 ← batch.add_new faulty s3
          let carry1 ← varve.session.Carry.next carry faulty1
          let s4 ← varve.source.Source.spent
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
              (alloc.vec.Vec.new Std.U16)
          ok (core.result.Result.Ok (batch.End.Void found.named found.silent
            carry1),
            {
              self1
                with
                last := (some batch.Step.Show),
                seed := s4,
                own :=
                  (alloc.vec.Vec.new
                    (zeroize.Zeroizing
                    (alloc.vec.Vec
                    Std.U16))),
                held := (alloc.vec.Vec.new varve.count.Held),
                values := z,
                carry := c1,
                signer := none
            })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          batch.End (core.convert.FromSame varve.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        batch.End (core.convert.FromSame varve.Abort) residual
    ok (r1, self1)

/-- [varve_keys::batch::{varve_keys::batch::Member}::shown]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.shown
  (self : batch.Member) (setup : varve.setup.Setup) (incoming : Slice Std.U8) :
  Result Bool
  := do
  let r ← batch.Member.read self setup self.base batch.Step.Reveal incoming
  match r with
  | core.result.Result.Ok posts =>
    let s := alloc.vec.Vec.deref posts
    let o ← varve.log.by s self.me
    ok (core.option.Option.is_some o)
  | core.result.Result.Err _ => ok false

/-- [varve_keys::batch::{varve_keys::batch::Member}::finish]:
    Source: 'varve-keys/src/batch.rs' -/
def _root_.varve_keys.batch.Member.finish
  (self : batch.Member) (setup : varve.setup.Setup) (incoming : Slice Std.U8) :
  Result ((core.result.Result batch.End varve.Abort) × batch.Member)
  := do
  let _ ← varve.wire.wipe_stack
  let a ← varve.session.Carry.impl.sid self.carry
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a setup.sid
  if b
  then ok (core.result.Result.Err varve.Abort.Order, self)
  else
    let b1 ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        batch.Step.Insts.CoreCmpPartialEqStep self.last (some
        batch.Step.Reveal)
    if b1
    then
      if setup.plan.timely
      then
        let b2 ← batch.Member.shown self setup incoming
        if b2
        then batch.Member.blame self setup incoming
        else ok (core.result.Result.Err varve.Abort.TooFew, self)
      else batch.Member.blame self setup incoming
    else
      match self.keys with
      | none => ok (core.result.Result.Err varve.Abort.Order, self)
      | some keys =>
        let a1 ← key.Keys.root keys
        let root ← hash.shown self.table_root a1
        let i ← 17#isize + 10#isize
        let i1 ← lift (IScalar.hcast .U8 i)
        let r ← varve.log.read setup.n setup.keys setup.sid i1 self.me incoming
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref val
          let r1 ← varve.session.collect setup root s incoming
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (o, o1) := core.option.Option.take self.keys
            let r2 ← batch.need o
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (batch.End.Keys val2 val1),
                { self with keys := o1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  batch.End (core.convert.FromSame varve.Abort) residual
              ok (r3, { self with keys := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                batch.End (core.convert.FromSame varve.Abort) residual
            ok (r2, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              batch.End (core.convert.FromSame varve.Abort) residual
          ok (r1, self)

end varve_keys
