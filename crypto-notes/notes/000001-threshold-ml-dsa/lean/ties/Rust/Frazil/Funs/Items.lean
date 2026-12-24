-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::items::in_slot]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.in_slot
  (count : Std.Usize) (slots : Std.Usize) (s : Std.Usize) :
  Result Std.Usize
  := do
  let i ← count + slots
  let i1 ← i - 1#usize
  let i2 ← i1 - s
  i2 / slots

/-- [frazil::items::LABEL]
    Source: 'frazil/src/items.rs' -/
@[global_simps, irreducible] def _root_.frazil.items.LABEL : Std.Usize := 52#usize

/-- [frazil::items::{frazil::items::Order}::made_kits]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.made_kits
  (self : items.Order) (p : profile.Profile) : Result Std.Usize := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  if b
  then ok self.kits
  else ok self.attempts

/-- [frazil::items::MOST]
    Source: 'frazil/src/items.rs' -/
@[global_simps, irreducible]
def _root_.frazil.items.MOST : Array Std.Usize 3#usize :=
  Array.make 3#usize [ 128#usize, 512#usize, 128#usize ]

/-- [frazil::items::_]
    Source: 'frazil/src/items.rs' -/
@[global_simps, irreducible]
def _root_.frazil.items._ : Result Unit := do
  let i ← Array.index_usize items.MOST 0#usize
  massert (i <= 256#usize)
  let i1 ← Array.index_usize items.MOST 2#usize
  massert (i1 <= 256#usize)

/-- [frazil::items::{impl core::clone::Clone for frazil::items::Order}::clone]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.Insts.CoreCloneClone.clone
  (self : items.Order) : Result items.Order := do
  ok self

/-- Trait implementation: [frazil::items::{impl core::clone::Clone for frazil::items::Order}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Order.Insts.CoreCloneClone : core.clone.Clone items.Order := {
  clone := items.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::items::{impl core::marker::Copy for frazil::items::Order}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Order.Insts.CoreMarkerCopy : core.marker.Copy items.Order := {
  cloneInst := items.Order.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::items::{impl core::marker::StructuralPartialEq for frazil::items::Order}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Order := {
}

/-- [frazil::items::{impl core::cmp::PartialEq<frazil::items::Order> for frazil::items::Order}::eq]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : items.Order) (other : items.Order) : Result Bool := do
  if self.short = other.short
  then
    if self.attempts = other.attempts
    then
      if self.kits = other.kits
      then
        if self.coins = other.coins
        then ok (self.turn = other.turn)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil::items::{impl core::cmp::PartialEq<frazil::items::Order> for frazil::items::Order}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
impl_def items.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  items.Order items.Order := {
  eq := items.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Order.Insts.CoreCmpPartialEqOrder
}

/-- [frazil::items::{impl core::cmp::Eq for frazil::items::Order}::assert_fields_are_eq]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::items::{impl core::cmp::Eq for frazil::items::Order}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Order.Insts.CoreCmpEq : core.cmp.Eq items.Order := {
  partialEqInst := items.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := items.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::items::{frazil::items::Order}::encode]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.encode
  (self : items.Order) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 8#usize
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
  let i4 ← lift (UScalar.cast .U8 self.turn)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ i3, i4 ]))
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [frazil::items::{frazil::items::Order}::fits]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.fits
  (self : items.Order) (p : profile.Profile) : Result Bool := do
  let i ← Array.index_usize items.MOST 0#usize
  let sizes : Bool ←
    if self.attempts <= i
    then
      do
      let i1 ← Array.index_usize items.MOST 1#usize
      if self.kits <= i1
      then let i2 ← Array.index_usize items.MOST 2#usize
           ok (self.coins <= i2)
      else ok false
    else ok false
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Two
  let turns ←
    if b
    then ok p.n
    else
      do
      let b1 ← profile.Profile.spreads p
      if b1
      then ok p.n
      else ok 1#usize
  let form : Bool ←
    if self.turn < turns
    then
      do
      let b1 ←
        profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
      if b1
      then ok true
      else ok (self.kits = 0#usize)
    else ok false
  if sizes
  then
    if form
    then let i1 ← self.attempts + self.kits
         ok (i1 > 0#usize)
    else ok false
  else ok false

/-- [frazil::items::{frazil::items::Order}::decode]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Order.decode
  (p : profile.Profile) (b : Slice Std.U8) :
  Result (core.result.Result items.Order seed_engine.Abort)
  := do
  let i := Slice.len b
  if i != 8#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 6#usize
    if i1 > 1#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← Slice.index_usize b 0#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ← Slice.index_usize b 1#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      let i6 ← 256#usize * i5
      let attempts ← i3 + i6
      let i7 ← Slice.index_usize b 2#usize
      let i8 ← lift (UScalar.cast .Usize i7)
      let i9 ← Slice.index_usize b 3#usize
      let i10 ← lift (UScalar.cast .Usize i9)
      let i11 ← 256#usize * i10
      let kits ← i8 + i11
      let i12 ← Slice.index_usize b 4#usize
      let i13 ← lift (UScalar.cast .Usize i12)
      let i14 ← Slice.index_usize b 5#usize
      let i15 ← lift (UScalar.cast .Usize i14)
      let i16 ← 256#usize * i15
      let coins ← i13 + i16
      let i17 ← Slice.index_usize b 6#usize
      let i18 ← Slice.index_usize b 7#usize
      let i19 ← lift (UScalar.cast .Usize i18)
      let b1 ←
        items.Order.fits
          { attempts, kits, coins, short := (i17 = 1#u8), turn := i19 } p
      if b1
      then
        ok (core.result.Result.Ok
          { attempts, kits, coins, short := (i17 = 1#u8), turn := i19 })
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::items::{impl core::ops::drop::Drop for frazil::items::Nonce}::drop]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Nonce.Insts.CoreOpsDropDrop.drop
  (self : items.Nonce) : Result items.Nonce := do
  let o ←
    match self.seed with
    | none => ok none
    | some seed =>
      do
      let seed1 ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) seed
      ok (some seed1)
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.x
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own
  ok { self with x := a, mask := v, own := v1, seed := o }

/-- Trait implementation: [frazil::items::{impl core::ops::drop::Drop for frazil::items::Nonce}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Nonce.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Nonce := {
  drop := items.Nonce.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::items::{impl core::ops::drop::Drop for frazil::items::Attempt}::drop]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Attempt.Insts.CoreOpsDropDrop.drop
  (self : items.Attempt) : Result items.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.packed
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.u
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.labels
  ok { packed := v, u := v1, gamma := v2, labels := v3 }

/-- Trait implementation: [frazil::items::{impl core::ops::drop::Drop for frazil::items::Attempt}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Attempt := {
  drop := items.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::items::{impl core::ops::drop::Drop for frazil::items::Kit}::drop]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Kit.Insts.CoreOpsDropDrop.drop
  (self : items.Kit) : Result items.Kit := do
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.mask
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.bits
  ok { self with mask := i, bits := v }

/-- Trait implementation: [frazil::items::{impl core::ops::drop::Drop for frazil::items::Kit}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Kit.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Kit := {
  drop := items.Kit.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::items::{impl core::ops::drop::Drop for frazil::items::Made}::drop]:
    Source: 'frazil/src/items.rs' -/
def _root_.frazil.items.Made.Insts.CoreOpsDropDrop.drop
  (self : items.Made) : Result items.Made := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.steps
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own_step
  ok { self with steps := v, own_step := v1 }

/-- Trait implementation: [frazil::items::{impl core::ops::drop::Drop for frazil::items::Made}]
    Source: 'frazil/src/items.rs' -/
@[reducible]
def _root_.frazil.items.Made.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Made := {
  drop := items.Made.Insts.CoreOpsDropDrop.drop
}

end frazil
