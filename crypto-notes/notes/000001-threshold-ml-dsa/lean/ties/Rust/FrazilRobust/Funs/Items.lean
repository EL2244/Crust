-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::items::{frazil_robust::items::Source}::slot]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.slot
  (self : items.Source) (index : Std.Usize) : Result Std.Usize := do
  index % self.slots

/-- [frazil_robust::items::term_key]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.term_key
  (attempt : Std.Usize) (j : Std.Usize) (l : Std.Usize) :
  Result Std.Usize
  := do
  let i ← frazil.sources.attempt attempt
  let i1 ← i + frazil.sources.LABELS
  let i2 ← i1 + 64#usize
  let i3 ← 32#usize * j
  let i4 ← i3 + l
  let i5 ← 2#usize * i4
  i2 + i5

/-- [frazil_robust::items::noise_key]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.noise_key
  (attempt : Std.Usize) (j : Std.Usize) : Result Std.Usize := do
  let i ← frazil.sources.attempt attempt
  let i1 ← i + frazil.sources.LABELS
  let i2 ← 2#usize * j
  i1 + i2

/-- [frazil_robust::items::{frazil_robust::items::Source}::preparers]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.preparers (self : items.Source) : Result Std.U32 := do
  ok self.birth.preparers

/-- [frazil_robust::items::{frazil_robust::items::Source}::panel]: loop body 0:
    Source: 'frazil-robust/src/items.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.items.Source.panel_loop.body
  (attempt : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← attempt + i
    let i2 := alloc.vec.Vec.len all
    let i3 ← i1 % i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i3
    let i5 ← 1#u32 <<< i4
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [frazil_robust::items::{frazil_robust::items::Source}::panel]: loop 0:
    Source: 'frazil-robust/src/items.rs' -/
@[rust_loop]
def _root_.frazil_robust.items.Source.panel_loop
  (iter : core.ops.range.Range Std.Usize) (attempt : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => items.Source.panel_loop.body attempt all iter1 out1)
    (iter, out)

/-- [frazil_robust::items::{frazil_robust::items::Source}::panel]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.panel
  (self : items.Source) (p : frazil.profile.Profile) (part : Std.Usize)
  (attempt : Std.Usize) :
  Result Std.U32
  := do
  let i ← items.Source.preparers self
  let all ← seed_engine.program.members i
  let i1 ← Array.index_usize p.panels part
  items.Source.panel_loop { start := 0#usize, «end» := i1 } attempt all 0#u32

/-- [frazil_robust::items::{impl core::ops::drop::Drop for frazil_robust::items::Kit}::drop]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Kit.Insts.CoreOpsDropDrop.drop
  (self : items.Kit) : Result items.Kit := do
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.mask
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.bits
  ok { self with mask := i, bits := v }

/-- [frazil_robust::items::{impl core::ops::drop::Drop for frazil_robust::items::Attempt}::drop]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Attempt.Insts.CoreOpsDropDrop.drop
  (self : items.Attempt) : Result items.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.lanes
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.u
  ok { self with lanes := v, u := v1 }

/-- [frazil_robust::items::{frazil_robust::items::Order}::fits]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Order.fits (self : items.Order) : Result Bool := do
  let i ← Array.index_usize frazil.items.MOST 0#usize
  if self.attempts <= i
  then
    let i1 ← Array.index_usize frazil.items.MOST 1#usize
    if self.kits <= i1
    then
      let i2 ← Array.index_usize frazil.items.MOST 2#usize
      if self.coins <= i2
      then let i3 ← self.attempts + self.kits
           ok (i3 > 0#usize)
      else ok false
    else ok false
  else ok false

/-- [frazil_robust::items::{frazil_robust::items::Order}::decode]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Order.decode
  (b : Slice Std.U8) :
  Result (core.result.Result items.Order seed_engine.Abort)
  := do
  let late := Array.repeat 32#usize 0#u8
  let (r, r1) ← letter.Reader.number 0#usize b 2#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← letter.Reader.number r1 b 2#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.number r3 b 2#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r6, r7) ← letter.Reader.number r5 b 1#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut late)
          let (r8, r9) ← letter.Reader.take r7 b 32#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val4
            let r10 ← letter.Reader.end r9 b
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let late1 := to_slice_mut_back s1
              if val3 > 1#usize
              then ok (core.result.Result.Err seed_engine.Abort.Malformed)
              else
                let b1 ←
                  items.Order.fits
                    {
                      attempts := val,
                      kits := val1,
                      coins := val2,
                      short := (val3 = 1#usize),
                      late := late1
                    }
                if b1
                then
                  ok (core.result.Result.Ok
                    {
                      attempts := val,
                      kits := val1,
                      coins := val2,
                      short := (val3 = 1#usize),
                      late := late1
                    })
                else ok (core.result.Result.Err seed_engine.Abort.Order)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                items.Order (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              items.Order (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            items.Order (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          items.Order (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        items.Order (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      items.Order (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::items::{frazil_robust::items::Source}::new]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.new
  (group : frazil.key.Group) (birth : seed_engine.firm.tally.Birth) :
  Result (core.result.Result items.Source seed_engine.Abort)
  := do
  let i ← core.num.U32.count_ones birth.preparers
  let m ← lift (UScalar.cast .Usize i)
  let s := alloc.vec.Vec.deref birth.body
  let r ← items.Order.decode s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 birth.kid
        group.kid
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 birth.setup
          group.setup
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i1 ← frazil.profile.Profile.all group.profile
        let i2 ← lift (~~~ i1)
        let i3 ← lift (birth.preparers &&& i2)
        if i3 != 0#u32
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          if m < group.profile.t
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let a ← seed_engine.firm.tally.Birth.rid birth
            let i4 ← 2#usize * group.profile.f
            let i5 ← m - i4
            ok (core.result.Result.Ok
              { birth, order := val, rid := a, slots := i5 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      items.Source (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::items::upto]: loop body 0:
    Source: 'frazil-robust/src/items.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.items.upto_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i => let out1 ← alloc.vec.Vec.push out i
              ok (cont (iter1, out1))

/-- [frazil_robust::items::upto]: loop 0:
    Source: 'frazil-robust/src/items.rs' -/
@[rust_loop]
def _root_.frazil_robust.items.upto_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => items.upto_loop.body iter1 out1)
    (iter, out)

/-- [frazil_robust::items::upto]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.upto (count : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  items.upto_loop { start := 0#usize, «end» := count } out

/-- [frazil_robust::items::{impl core::clone::Clone for frazil_robust::items::Order}::clone]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Order.Insts.CoreCloneClone.clone
  (self : items.Order) : Result items.Order := do
  ok self

/-- [frazil_robust::items::{impl core::clone::Clone for frazil_robust::items::Source}::clone]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.Insts.CoreCloneClone.clone
  (self : items.Source) : Result items.Source := do
  let b ← seed_engine.firm.tally.Birth.Insts.CoreCloneClone.clone self.birth
  let o ← items.Order.Insts.CoreCloneClone.clone self.order
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.rid
  let i ← lift (core.clone.impls.CloneUsize.clone self.slots)
  ok { birth := b, order := o, rid := a, slots := i }

/-- [frazil_robust::items::BODY]
    Source: 'frazil-robust/src/items.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.items.BODY : Std.Usize := 39#usize

/-- [frazil_robust::items::{frazil_robust::items::Source}::BYTES]
    Source: 'frazil-robust/src/items.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.items.Source.BYTES : Result Std.Usize := 132#usize + items.BODY

/-- [frazil_robust::items::{impl core::default::Default for frazil_robust::items::Told}::default]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Told.Insts.CoreDefaultDefault.default : Result items.Told := do
  ok
    {
      shown := (core.default.DefaultU32.default),
      kept := (core.default.DefaultU128.default)
    }

/-- [frazil_robust::items::{frazil_robust::items::Order}::encode]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Order.encode
  (self : items.Order) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 items.BODY
  let i ← lift (UScalar.cast .U16 self.attempts)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i1 ← lift (UScalar.cast .U16 self.kits)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i2 ← lift (UScalar.cast .U16 self.coins)
  let a2 ← lift (core.num.U16.to_le_bytes i2)
  let s2 ← lift (Array.to_slice a2)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let i3 ← lift (UScalar.cast_fromBool .U8 self.short)
  let out4 ← alloc.vec.Vec.push out3 i3
  let s3 ← lift (Array.to_slice self.late)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s3

/-- Trait implementation: [frazil_robust::items::{impl core::clone::Clone for frazil_robust::items::Order}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Order.Insts.CoreCloneClone : core.clone.Clone items.Order := {
  clone := items.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::items::{impl core::marker::Copy for frazil_robust::items::Order}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Order.Insts.CoreMarkerCopy : core.marker.Copy items.Order := {
  cloneInst := items.Order.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::items::{impl core::marker::StructuralPartialEq for frazil_robust::items::Order}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Order := {
}

/-- [frazil_robust::items::{impl core::cmp::PartialEq<frazil_robust::items::Order> for frazil_robust::items::Order}::eq]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : items.Order) (other : items.Order) : Result Bool := do
  if self.short = other.short
  then
    if self.attempts = other.attempts
    then
      if self.kits = other.kits
      then
        if self.coins = other.coins
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            self.late other.late
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::items::{impl core::cmp::PartialEq<frazil_robust::items::Order> for frazil_robust::items::Order}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
impl_def items.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  items.Order items.Order := {
  eq := items.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Order.Insts.CoreCmpPartialEqOrder
}

/-- [frazil_robust::items::{impl core::cmp::Eq for frazil_robust::items::Order}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::items::{impl core::cmp::Eq for frazil_robust::items::Order}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Order.Insts.CoreCmpEq : core.cmp.Eq items.Order := {
  partialEqInst := items.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := items.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [frazil_robust::items::{impl core::clone::Clone for frazil_robust::items::Source}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Source.Insts.CoreCloneClone : core.clone.Clone items.Source := {
  clone := items.Source.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::items::{impl core::marker::StructuralPartialEq for frazil_robust::items::Source}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Source.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Source := {
}

/-- [frazil_robust::items::{impl core::cmp::PartialEq<frazil_robust::items::Source> for frazil_robust::items::Source}::eq]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.Insts.CoreCmpPartialEqSource.eq
  (self : items.Source) (other : items.Source) : Result Bool := do
  let b ←
    seed_engine.firm.tally.Birth.Insts.CoreCmpPartialEqBirth.eq self.birth
      other.birth
  if b
  then
    let b1 ← items.Order.Insts.CoreCmpPartialEqOrder.eq self.order other.order
    if b1
    then
      let b2 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
          other.rid
      if b2
      then ok (self.slots = other.slots)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::items::{impl core::cmp::PartialEq<frazil_robust::items::Source> for frazil_robust::items::Source}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
impl_def items.Source.Insts.CoreCmpPartialEqSource : core.cmp.PartialEq
  items.Source items.Source := {
  eq := items.Source.Insts.CoreCmpPartialEqSource.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Source.Insts.CoreCmpPartialEqSource
}

/-- [frazil_robust::items::{impl core::cmp::Eq for frazil_robust::items::Source}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Source.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Source) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::items::{impl core::cmp::Eq for frazil_robust::items::Source}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Source.Insts.CoreCmpEq : core.cmp.Eq items.Source := {
  partialEqInst := items.Source.Insts.CoreCmpPartialEqSource
  assert_fields_are_eq := items.Source.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::items::{impl core::clone::Clone for frazil_robust::items::Told}::clone]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Told.Insts.CoreCloneClone.clone
  (self : items.Told) : Result items.Told := do
  ok self

/-- Trait implementation: [frazil_robust::items::{impl core::clone::Clone for frazil_robust::items::Told}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Told.Insts.CoreCloneClone : core.clone.Clone items.Told := {
  clone := items.Told.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::items::{impl core::marker::Copy for frazil_robust::items::Told}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Told.Insts.CoreMarkerCopy : core.marker.Copy items.Told := {
  cloneInst := items.Told.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::items::{impl core::default::Default for frazil_robust::items::Told}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Told.Insts.CoreDefaultDefault : core.default.Default items.Told := {
  default := items.Told.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::items::{impl core::marker::StructuralPartialEq for frazil_robust::items::Told}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Told.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Told := {
}

/-- [frazil_robust::items::{impl core::cmp::PartialEq<frazil_robust::items::Told> for frazil_robust::items::Told}::eq]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Told.Insts.CoreCmpPartialEqTold.eq
  (self : items.Told) (other : items.Told) : Result Bool := do
  if self.shown = other.shown
  then ok (self.kept = other.kept)
  else ok false

/-- Trait implementation: [frazil_robust::items::{impl core::cmp::PartialEq<frazil_robust::items::Told> for frazil_robust::items::Told}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
impl_def items.Told.Insts.CoreCmpPartialEqTold : core.cmp.PartialEq items.Told
  items.Told := {
  eq := items.Told.Insts.CoreCmpPartialEqTold.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Told.Insts.CoreCmpPartialEqTold
}

/-- [frazil_robust::items::{impl core::cmp::Eq for frazil_robust::items::Told}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Told.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Told) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::items::{impl core::cmp::Eq for frazil_robust::items::Told}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Told.Insts.CoreCmpEq : core.cmp.Eq items.Told := {
  partialEqInst := items.Told.Insts.CoreCmpPartialEqTold
  assert_fields_are_eq := items.Told.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::items::{impl core::default::Default for frazil_robust::items::Attempt}::default]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Attempt.Insts.CoreDefaultDefault.default : Result items.Attempt := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  ok { lanes := v, u := v1, shown := v2 }

/-- Trait implementation: [frazil_robust::items::{impl core::default::Default for frazil_robust::items::Attempt}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Attempt.Insts.CoreDefaultDefault : core.default.Default items.Attempt
  := {
  default := items.Attempt.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::items::{impl core::ops::drop::Drop for frazil_robust::items::Attempt}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Attempt := {
  drop := items.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::items::{impl core::default::Default for frazil_robust::items::Kit}::default]:
    Source: 'frazil-robust/src/items.rs' -/
def _root_.frazil_robust.items.Kit.Insts.CoreDefaultDefault.default : Result items.Kit := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let t ← items.Told.Insts.CoreDefaultDefault.default
  ok { mask := (core.default.DefaultU64.default), bits := v, told := t }

/-- Trait implementation: [frazil_robust::items::{impl core::default::Default for frazil_robust::items::Kit}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Kit.Insts.CoreDefaultDefault : core.default.Default items.Kit := {
  default := items.Kit.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::items::{impl core::ops::drop::Drop for frazil_robust::items::Kit}]
    Source: 'frazil-robust/src/items.rs' -/
@[reducible]
def _root_.frazil_robust.items.Kit.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Kit := {
  drop := items.Kit.Insts.CoreOpsDropDrop.drop
}

end frazil_robust
