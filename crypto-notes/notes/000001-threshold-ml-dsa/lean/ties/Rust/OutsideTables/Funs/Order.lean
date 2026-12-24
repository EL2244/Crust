-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::order::{outside_tables::order::Order}::inner]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.inner (self : order.Order) : Result frazil.items.Order := do
  let attempts ← Array.index_usize self.counts 0#usize
  let kits ← Array.index_usize self.counts 1#usize
  let coins ← Array.index_usize self.counts 2#usize
  ok { attempts, kits, coins, short := self.short, turn := 0#usize }

/-- [outside_tables::order::{outside_tables::order::Order}::encode]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.encode
  (self : order.Order) (salts : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let o ← order.Order.inner self
  let out ← frazil.items.Order.encode o
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) out
      7#usize
  let i ← lift (UScalar.cast .U8 self.turn)
  let out1 := index_mut_back i
  let a ← lift (core.num.U64.to_le_bytes self.signers)
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 salts

/-- [outside_tables::order::{outside_tables::order::Order}::fits]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.fits
  (self : order.Order) (p : profile.Profile) : Result Bool := do
  let i ← Array.index_usize self.counts 1#usize
  let i1 ← profile.Profile.slots p
  let whole ← core.num.Usize.is_multiple_of i i1
  let o ← order.Order.inner self
  let b ← frazil.items.Order.fits o p.inner
  if b
  then
    if whole
    then
      if self.turn < p.m
      then profile.Profile.admits p self.signers
      else ok false
    else ok false
  else ok false

/-- [outside_tables::order::{outside_tables::order::Order}::decode]: loop body 0:
    Source: 'outside-tables/src/order.rs' -/
@[rust_loop_body]
def _root_.outside_tables.order.Order.decode_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (counts : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done counts)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize b i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize b i5
    let i7 ← lift (UScalar.cast .Usize i6)
    let i8 ← 256#usize * i7
    let i9 ← i3 + i8
    let a ← Array.update counts i i9
    ok (cont (iter1, a))

/-- [outside_tables::order::{outside_tables::order::Order}::decode]: loop 0:
    Source: 'outside-tables/src/order.rs' -/
@[rust_loop]
def _root_.outside_tables.order.Order.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (counts : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, counts1) => order.Order.decode_loop0.body b iter1 counts1)
    (iter, counts)

/-- [outside_tables::order::{outside_tables::order::Order}::decode]: loop body 1:
    Source: 'outside-tables/src/order.rs' -/
@[rust_loop_body]
def _root_.outside_tables.order.Order.decode_loop1.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (signers : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signers)
  | some i =>
    let i1 ← 8#usize + i
    let i2 ← Slice.index_usize b i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← 8#usize * i
    let i5 ← i3 <<< i4
    let signers1 ← lift (signers ||| i5)
    ok (cont (iter1, signers1))

/-- [outside_tables::order::{outside_tables::order::Order}::decode]: loop 1:
    Source: 'outside-tables/src/order.rs' -/
@[rust_loop]
def _root_.outside_tables.order.Order.decode_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (signers : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, signers1) => order.Order.decode_loop1.body b iter1 signers1)
    (iter, signers)

/-- [outside_tables::order::{outside_tables::order::Order}::decode]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.decode
  (p : profile.Profile) (b : Slice Std.U8) :
  Result (core.result.Result order.Order seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← 64#usize * p.t
  let i2 ← 16#usize + i1
  if i != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 ← Slice.index_usize b 6#usize
    if i3 > 1#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let counts := Array.repeat 3#usize 0#usize
      let counts1 ←
        order.Order.decode_loop0 { start := 0#usize, «end» := 3#usize } b
          counts
      let signers ←
        order.Order.decode_loop1 { start := 0#usize, «end» := 8#usize } b 0#u64
      let i4 ← Slice.index_usize b 6#usize
      let i5 ← Slice.index_usize b 7#usize
      let i6 ← lift (UScalar.cast .Usize i5)
      let b1 ←
        order.Order.fits
          { counts := counts1, short := (i4 = 1#u8), turn := i6, signers } p
      if b1
      then
        ok (core.result.Result.Ok
          { counts := counts1, short := (i4 = 1#u8), turn := i6, signers })
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::order::{impl core::clone::Clone for outside_tables::order::Order}::clone]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.Insts.CoreCloneClone.clone
  (self : order.Order) : Result order.Order := do
  ok self

/-- Trait implementation: [outside_tables::order::{impl core::clone::Clone for outside_tables::order::Order}]
    Source: 'outside-tables/src/order.rs' -/
@[reducible]
def _root_.outside_tables.order.Order.Insts.CoreCloneClone : core.clone.Clone order.Order := {
  clone := order.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::order::{impl core::marker::Copy for outside_tables::order::Order}]
    Source: 'outside-tables/src/order.rs' -/
@[reducible]
def _root_.outside_tables.order.Order.Insts.CoreMarkerCopy : core.marker.Copy order.Order := {
  cloneInst := order.Order.Insts.CoreCloneClone
}

/-- Trait implementation: [outside_tables::order::{impl core::marker::StructuralPartialEq for outside_tables::order::Order}]
    Source: 'outside-tables/src/order.rs' -/
@[reducible]
def _root_.outside_tables.order.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq order.Order := {
}

/-- [outside_tables::order::{impl core::cmp::PartialEq<outside_tables::order::Order> for outside_tables::order::Order}::eq]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : order.Order) (other : order.Order) : Result Bool := do
  if self.short = other.short
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize self.counts
        other.counts
    if b
    then
      if self.turn = other.turn
      then ok (self.signers = other.signers)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [outside_tables::order::{impl core::cmp::PartialEq<outside_tables::order::Order> for outside_tables::order::Order}]
    Source: 'outside-tables/src/order.rs' -/
@[reducible]
impl_def order.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  order.Order order.Order := {
  eq := order.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    order.Order.Insts.CoreCmpPartialEqOrder
}

/-- [outside_tables::order::{impl core::cmp::Eq for outside_tables::order::Order}::assert_fields_are_eq]:
    Source: 'outside-tables/src/order.rs' -/
def _root_.outside_tables.order.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : order.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::order::{impl core::cmp::Eq for outside_tables::order::Order}]
    Source: 'outside-tables/src/order.rs' -/
@[reducible]
def _root_.outside_tables.order.Order.Insts.CoreCmpEq : core.cmp.Eq order.Order := {
  partialEqInst := order.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := order.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

end outside_tables
