-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::view::{outside_tables::view::Name}::short]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.Name.short (self : view.Name) : Result (Array Std.U8 10#usize) := do
  let out := Array.repeat 10#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 8#usize }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.rid
      { «end» := 8#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i ← lift (UScalar.cast .U8 self.index)
  let i1 ← self.index >>> 8#i32
  let i2 ← lift (UScalar.cast .U8 i1)
  let out1 := index_mut_back s2
  let out2 ← Array.update out1 8#usize i
  Array.update out2 9#usize i2

/-- [outside_tables::view::{impl core::clone::Clone for outside_tables::view::Name}::clone]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.Name.Insts.CoreCloneClone.clone
  (self : view.Name) : Result view.Name := do
  ok self

/-- Trait implementation: [outside_tables::view::{impl core::clone::Clone for outside_tables::view::Name}]
    Source: 'outside-tables/src/view.rs' -/
@[reducible]
def _root_.outside_tables.view.Name.Insts.CoreCloneClone : core.clone.Clone view.Name := {
  clone := view.Name.Insts.CoreCloneClone.clone
}

/-- [outside_tables::view::RESPOND]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.RESPOND : Std.U8 := 5#u8

/-- [outside_tables::view::ANSWER]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.ANSWER : Std.U8 := 4#u8

/-- [outside_tables::view::OPEN]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.OPEN : Std.U8 := 3#u8

/-- [outside_tables::view::COMMITMENT]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.COMMITMENT : Std.Usize := 2688#usize

/-- [outside_tables::view::SPEND]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.SPEND : Std.U8 := 8#u8

/-- [outside_tables::view::LIST]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.LIST : Std.U8 := 0#u8

/-- [outside_tables::view::{outside_tables::view::Name}::bytes]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.Name.bytes (self : view.Name) : Result (Array Std.U8 67#usize) := do
  let out := Array.repeat 67#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 64#usize }
  let s1 ← lift (Array.to_slice self.rid)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i ← lift (UScalar.cast .U8 self.index)
  let i1 ← self.index >>> 8#i32
  let i2 ← lift (UScalar.cast .U8 i1)
  let out1 := index_mut_back s2
  let out2 ← Array.update out1 64#usize self.kind
  let out3 ← Array.update out2 65#usize i
  Array.update out3 66#usize i2

/-- [outside_tables::view::list]: loop body 0:
    Source: 'outside-tables/src/view.rs' -/
@[rust_loop_body]
def _root_.outside_tables.view.list_loop.body
  (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (a, _) ← Slice.index_usize positions i
    let s ← lift (Array.to_slice a)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    let (_, n) ← Slice.index_usize positions i
    let a1 ← view.Name.bytes n
    let s1 ← lift (Array.to_slice a1)
    let all2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all1 s1
    ok (cont (iter1, all2))

/-- [outside_tables::view::list]: loop 0:
    Source: 'outside-tables/src/view.rs' -/
@[rust_loop]
def _root_.outside_tables.view.list_loop
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => view.list_loop.body positions iter1 all1)
    (iter, all)

/-- [outside_tables::view::list]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.list
  (record : key.Record) (p : (Std.U64 × (Array Std.U8 64#usize)))
  (coin : (view.Name × (Slice Std.U8)))
  (positions : Slice ((Array Std.U8 64#usize) × view.Name)) :
  Result (Array Std.U8 64#usize)
  := do
  let (signers, mu) := p
  let (n, s) := coin
  let i := Slice.len positions
  let i1 ← 131#usize * i
  let i2 ← 1#usize + i1
  let all := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len positions
  let i4 ← lift (UScalar.cast .U8 i3)
  let all1 ← alloc.vec.Vec.push all i4
  let i5 := Slice.len positions
  let all2 ← view.list_loop { start := 0#usize, «end» := i5 } positions all1
  let set ← lift (core.num.U64.to_le_bytes signers)
  let «name» ← view.Name.bytes n
  let s1 ← lift (Array.to_slice record.name)
  let s2 ← lift (Array.to_slice set)
  let s3 ← lift (Array.to_slice mu)
  let s4 ← lift (Array.to_slice «name»)
  let s5 := alloc.vec.Vec.deref all2
  let s6 ← lift (Array.to_slice (Array.make 6#usize [ s1, s2, s3, s4, s, s5 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/list") s6

/-- [outside_tables::view::attempt]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.attempt
  («name» : view.Name) (commitment : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← view.Name.bytes «name»
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, commitment ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/attempt") s1

/-- [outside_tables::view::CLOSE]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.CLOSE : Std.U8 := 7#u8

/-- [outside_tables::view::SHOW]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.SHOW : Std.U8 := 6#u8

/-- [outside_tables::view::coin]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.coin
  (record : key.Record) («name» : view.Name) (seeds : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len seeds
  let i1 ← 131#usize + i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ← lift (Array.to_slice record.kid)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a ← view.Name.bytes «name»
  let s1 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 seeds

/-- [outside_tables::view::MASK]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.MASK : Std.U8 := 2#u8

/-- [outside_tables::view::SEEDS]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.SEEDS : Std.U8 := 1#u8

/-- [outside_tables::view::KIT]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.KIT : Std.U8 := 1#u8

/-- [outside_tables::view::COIN]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.COIN : Std.U8 := 2#u8

/-- [outside_tables::view::masked]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.masked
  (first : Array Std.U8 64#usize) (position : Std.Usize)
  (pick : moulin_core.pick.Pick) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U32 pick.offset)
  let offset ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice first)
  let i1 ← lift (UScalar.cast .U8 position)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice pick.ctilde)
  let s3 ← lift (Array.to_slice offset)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/mask") s4

/-- [outside_tables::view::told]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.told
  (step : Std.U8) (before : Array Std.U8 64#usize) (value : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s1 ← lift (Array.to_slice before)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, value ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/told") s2

/-- [outside_tables::view::ATTEMPT]
    Source: 'outside-tables/src/view.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.view.ATTEMPT : Std.U8 := 0#u8

/-- [outside_tables::view::{impl core::cmp::PartialEq<outside_tables::view::Name> for outside_tables::view::Name}::eq]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.Name.Insts.CoreCmpPartialEqName.eq
  (self : view.Name) (other : view.Name) : Result Bool := do
  if self.kind = other.kind
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
        other.rid
    if b
    then ok (self.index = other.index)
    else ok false
  else ok false

/-- Trait implementation: [outside_tables::view::{impl core::cmp::PartialEq<outside_tables::view::Name> for outside_tables::view::Name}]
    Source: 'outside-tables/src/view.rs' -/
@[reducible]
impl_def view.Name.Insts.CoreCmpPartialEqName : core.cmp.PartialEq view.Name
  view.Name := {
  eq := view.Name.Insts.CoreCmpPartialEqName.eq
  ne := core.cmp.PartialEq.ne.trait_default
    view.Name.Insts.CoreCmpPartialEqName
}

/-- Trait implementation: [outside_tables::view::{impl core::marker::Copy for outside_tables::view::Name}]
    Source: 'outside-tables/src/view.rs' -/
@[reducible]
def _root_.outside_tables.view.Name.Insts.CoreMarkerCopy : core.marker.Copy view.Name := {
  cloneInst := view.Name.Insts.CoreCloneClone
}

/-- Trait implementation: [outside_tables::view::{impl core::marker::StructuralPartialEq for outside_tables::view::Name}]
    Source: 'outside-tables/src/view.rs' -/
@[reducible]
def _root_.outside_tables.view.Name.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq view.Name := {
}

/-- [outside_tables::view::{impl core::cmp::Eq for outside_tables::view::Name}::assert_fields_are_eq]:
    Source: 'outside-tables/src/view.rs' -/
def _root_.outside_tables.view.Name.Insts.CoreCmpEq.assert_fields_are_eq
  (self : view.Name) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::view::{impl core::cmp::Eq for outside_tables::view::Name}]
    Source: 'outside-tables/src/view.rs' -/
@[reducible]
def _root_.outside_tables.view.Name.Insts.CoreCmpEq : core.cmp.Eq view.Name := {
  partialEqInst := view.Name.Insts.CoreCmpPartialEqName
  assert_fields_are_eq := view.Name.Insts.CoreCmpEq.assert_fields_are_eq
}

end outside_tables
