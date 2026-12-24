-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::items::MOST]
    Source: 'frazil-large/src/items.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.items.MOST : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 144#usize, 576#usize ]

/-- [frazil_large::items::{impl core::clone::Clone for frazil_large::items::Order}::clone]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.Insts.CoreCloneClone.clone
  (self : items.Order) : Result items.Order := do
  ok self

/-- Trait implementation: [frazil_large::items::{impl core::clone::Clone for frazil_large::items::Order}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Order.Insts.CoreCloneClone : core.clone.Clone items.Order := {
  clone := items.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_large::items::{impl core::marker::Copy for frazil_large::items::Order}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Order.Insts.CoreMarkerCopy : core.marker.Copy items.Order := {
  cloneInst := items.Order.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_large::items::{impl core::marker::StructuralPartialEq for frazil_large::items::Order}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Order := {
}

/-- [frazil_large::items::{impl core::cmp::PartialEq<frazil_large::items::Order> for frazil_large::items::Order}::eq]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : items.Order) (other : items.Order) : Result Bool := do
  if self.kits = other.kits
  then
    if self.short = other.short
    then ok (self.count = other.count)
    else ok false
  else ok false

/-- Trait implementation: [frazil_large::items::{impl core::cmp::PartialEq<frazil_large::items::Order> for frazil_large::items::Order}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
impl_def items.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  items.Order items.Order := {
  eq := items.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Order.Insts.CoreCmpPartialEqOrder
}

/-- [frazil_large::items::{impl core::cmp::Eq for frazil_large::items::Order}::assert_fields_are_eq]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_large::items::{impl core::cmp::Eq for frazil_large::items::Order}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Order.Insts.CoreCmpEq : core.cmp.Eq items.Order := {
  partialEqInst := items.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := items.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_large::items::LOAD]
    Source: 'frazil-large/src/items.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.items.LOAD : items.Order :=
  { kits := false, count := 0#usize, short := false }

/-- [frazil_large::items::{impl core::clone::Clone for frazil_large::items::Seat}::clone]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Seat.Insts.CoreCloneClone.clone
  (self : items.Seat) : Result items.Seat := do
  ok self

/-- Trait implementation: [frazil_large::items::{impl core::clone::Clone for frazil_large::items::Seat}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Seat.Insts.CoreCloneClone : core.clone.Clone items.Seat := {
  clone := items.Seat.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_large::items::{impl core::marker::Copy for frazil_large::items::Seat}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Seat.Insts.CoreMarkerCopy : core.marker.Copy items.Seat := {
  cloneInst := items.Seat.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_large::items::{impl core::marker::StructuralPartialEq for frazil_large::items::Seat}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Seat.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Seat := {
}

/-- [frazil_large::items::{impl core::cmp::PartialEq<frazil_large::items::Seat> for frazil_large::items::Seat}::eq]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Seat.Insts.CoreCmpPartialEqSeat.eq
  (self : items.Seat) (other : items.Seat) : Result Bool := do
  let b ←
    profile.Profile.Insts.CoreCmpPartialEqProfile.eq self.profile other.profile
  if b
  then
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.load
      other.load
  else ok false

/-- Trait implementation: [frazil_large::items::{impl core::cmp::PartialEq<frazil_large::items::Seat> for frazil_large::items::Seat}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
impl_def items.Seat.Insts.CoreCmpPartialEqSeat : core.cmp.PartialEq items.Seat
  items.Seat := {
  eq := items.Seat.Insts.CoreCmpPartialEqSeat.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Seat.Insts.CoreCmpPartialEqSeat
}

/-- [frazil_large::items::{impl core::cmp::Eq for frazil_large::items::Seat}::assert_fields_are_eq]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Seat.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Seat) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_large::items::{impl core::cmp::Eq for frazil_large::items::Seat}]
    Source: 'frazil-large/src/items.rs' -/
@[reducible]
def _root_.frazil_large.items.Seat.Insts.CoreCmpEq : core.cmp.Eq items.Seat := {
  partialEqInst := items.Seat.Insts.CoreCmpPartialEqSeat
  assert_fields_are_eq := items.Seat.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_large::items::{frazil_large::items::Order}::attempts]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.attempts (self : items.Order) : Result Bool := do
  if self.kits
  then ok false
  else ok (self.count > 0#usize)

/-- [frazil_large::items::{frazil_large::items::Order}::encode]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.encode
  (self : items.Order) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast_fromBool .U8 self.kits)
  let i1 ← lift (UScalar.cast .U8 self.count)
  let i2 ← self.count >>> 8#i32
  let i3 ← lift (UScalar.cast .U8 i2)
  let i4 ← lift (UScalar.cast_fromBool .U8 self.short)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i, i1, i3, i4 ] : Array
      Std.U8 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [frazil_large::items::{frazil_large::items::Seat}::body]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Seat.body
  (self : items.Seat) (key1 : profile.Profile) (order : items.Order) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← items.Order.encode order
  if key1.absent
  then
    let v ← profile.Profile.members self.profile
    let s := alloc.vec.Vec.deref v
    let v1 ← profile.Profile.put_set key1 s
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    let i ← lift (UScalar.cast .U8 self.profile.terms.slots)
    let out2 ← alloc.vec.Vec.push out1 i
    let b ← items.Order.attempts order
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← 64#usize * i1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.load
        { «end» := i2 }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  else ok out

/-- [frazil_large::items::{frazil_large::items::Order}::loads]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.loads (self : items.Order) : Result Bool := do
  items.Order.Insts.CoreCmpPartialEqOrder.eq self items.LOAD

/-- [frazil_large::items::{frazil_large::items::Order}::fits]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.fits (self : items.Order) : Result Bool := do
  if self.count >= 1#usize
  then
    let i ← lift (UScalar.cast_fromBool .Usize self.kits)
    let i1 ← Array.index_usize items.MOST i
    if self.count <= i1
    then let b ← if self.kits
                 then ok self.short
                 else ok false
         ok (¬ b)
    else ok false
  else
    let b ← items.Order.loads self
    if b
    then
      let i ← lift (UScalar.cast_fromBool .Usize self.kits)
      let i1 ← Array.index_usize items.MOST i
      if self.count <= i1
      then let b1 ← if self.kits
                    then ok self.short
                    else ok false
           ok (¬ b1)
      else ok false
    else ok false

/-- [frazil_large::items::{frazil_large::items::Order}::decode]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.decode
  (b : Slice Std.U8) :
  Result (core.result.Result items.Order seed_engine.Abort)
  := do
  let i := Slice.len b
  if i != 4#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 0#usize
    if i1 > 1#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← Slice.index_usize b 3#usize
      if i2 > 1#u8
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let i3 ← Slice.index_usize b 0#usize
        let i4 ← Slice.index_usize b 1#usize
        let i5 ← lift (UScalar.cast .Usize i4)
        let i6 ← Slice.index_usize b 2#usize
        let i7 ← lift (UScalar.cast .Usize i6)
        let i8 ← 256#usize * i7
        let i9 ← i5 + i8
        let i10 ← Slice.index_usize b 3#usize
        let b1 ←
          items.Order.fits
            { kits := (i3 = 1#u8), count := i9, short := (i10 = 1#u8) }
        if b1
        then
          ok (core.result.Result.Ok
            { kits := (i3 = 1#u8), count := i9, short := (i10 = 1#u8) })
        else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::items::{frazil_large::items::Seat}::read]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Seat.read
  (key1 : profile.Profile) (b : Slice Std.U8) :
  Result (core.result.Result (items.Order × items.Seat) seed_engine.Abort)
  := do
  let i ← profile.Profile.set_bytes key1
  let i1 ← i + 1#usize
  let i2 ← lift (UScalar.cast_fromBool .Usize key1.absent)
  let i3 ← i1 * i2
  let head ← 4#usize + i3
  let load := Array.repeat 64#usize 0#u8
  let i4 := Slice.len b
  if i4 < head
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := 4#usize }
    let r ← items.Order.decode s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i5 := Slice.len b
      let (b1, b2) ←
        if key1.absent
        then do
             let b3 ← items.Order.attempts val
             ok (true, b3)
        else ok (false, false)
      let i6 ← lift (UScalar.cast_fromBool .Usize b2)
      let i7 ← 64#usize * i6
      let i8 ← head + i7
      if i5 != i8
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        if b1
        then
          let i9 := Slice.len b
          let i10 ← i9 - head
          let (s1, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) load
              { «end» := i10 }
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := head }
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
          let i11 ← head - 1#usize
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 4#usize, «end» := i11 }
          let v ← profile.Profile.take_set s4
          let s5 := alloc.vec.Vec.deref v
          let i12 ← head - 1#usize
          let i13 ← Slice.index_usize b i12
          let i14 ← lift (UScalar.cast .Usize i13)
          let o ← profile.Profile.among { key1 with absent := true } s5 i14
          match o with
          | none => ok (core.result.Result.Err seed_engine.Abort.Order)
          | some profile1 =>
            let load1 := index_mut_back s3
            ok (core.result.Result.Ok (val,
              { profile := profile1, load := load1 }))
        else
          let b3 ← items.Order.loads val
          if b3
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            ok (core.result.Result.Ok (val,
              { profile := { key1 with absent := false }, load }))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (items.Order × items.Seat) (core.convert.FromSame seed_engine.Abort)
        residual

/-- [frazil_large::items::{frazil_large::items::Order}::fold]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.fold
  (self : items.Order) (p : profile.Profile) : Result Std.Usize := do
  let b ← items.Order.attempts self
  if b
  then
    let i ← profile.Profile.values p
    let i1 ← i / self.count
    let i2 ← core.cmp.impls.OrdUsize.clamp i1 1#usize 16#usize
    let i3 ← core.num.Usize.ilog2 i2
    1#usize <<< i3
  else ok 1#usize

/-- [frazil_large::items::{frazil_large::items::Order}::sets]:
    Source: 'frazil-large/src/items.rs' -/
def _root_.frazil_large.items.Order.sets
  (self : items.Order) (p : profile.Profile) : Result Std.Usize := do
  let i ← profile.Profile.values p
  core.num.Usize.div_ceil self.count i

end frazil_large
