-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Tables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::params::DENOMINATOR]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.DENOMINATOR : Std.I64 := 10000#i64

/-- [all_live::params::L]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.L : Std.Usize := 5#usize

/-- [all_live::params::RESPONSE]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible]
def _root_.all_live.params.RESPONSE : Result Std.Usize := 736#usize * params.L

/-- [all_live::params::K]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.K : Std.Usize := 6#usize

/-- [all_live::params::{all_live::params::Row}::padded_len]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.padded_len (self : params.Row) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← 32#usize * i
  i1 * params.K

/-- [all_live::params::{all_live::params::Row}::parties]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.parties (self : params.Row) : Result Std.Usize := do
  core.convert.IntoFrom.into core.convert.FromUsizeU16 self.n

/-- [all_live::params::TAU]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.TAU : Std.I64 := 49#i64

/-- [all_live::params::HASH]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.HASH : Std.Usize := 48#usize

/-- [all_live::params::FILTER]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.FILTER : Std.I64 := 1250#i64

/-- [all_live::params::ANSWERS]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.ANSWERS : Std.Usize := 2#usize

/-- [all_live::params::{impl core::cmp::PartialEq<all_live::params::Pieces> for all_live::params::Pieces}::eq]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Pieces.Insts.CoreCmpPartialEqPieces.eq
  (self : params.Pieces) (other : params.Pieces) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [all_live::params::{all_live::params::Row}::range]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.range (self : params.Row) : Result (Std.I32 × Std.I32) := do
  let b ←
    params.Pieces.Insts.CoreCmpPartialEqPieces.eq self.kind
      params.Pieces.Narrow
  if b
  then
    let i ← Array.index_usize self.weights 0#usize
    let i1 ← Array.index_usize self.weights 1#usize
    let i2 ← i + i1
    let i3 ← Array.index_usize self.weights 2#usize
    let i4 ← i2 + i3
    let i5 ← Array.index_usize self.weights 3#usize
    let i6 ← i4 + i5
    let i7 ← Array.index_usize self.weights 4#usize
    let i8 ← i6 + i7
    let i9 ← i8 / 2#i32
    ok (i9, 1#i32)
  else ok (4#i32, 4#i32)

/-- [all_live::params::RESERVE]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible] def _root_.all_live.params.RESERVE : Std.U64 := 2798978#u64

/-- [all_live::params::PIECE]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible]
def _root_.all_live.params.PIECE : Result Std.Usize := do
  let i ← params.L + params.K
  128#usize * i

/-- [all_live::params::{all_live::params::Row}::share_len]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.share_len (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.parties self
  let i1 ← 32#usize * i
  let i2 ← params.PIECE
  i2 + i1

/-- [all_live::params::{all_live::params::Row}::name]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.name (self : params.Row) : Result (Array Std.U8 3#usize) := do
  let b ←
    params.Pieces.Insts.CoreCmpPartialEqPieces.eq self.kind
      params.Pieces.Narrow
  let i ← if b
          then ok 1#u8
          else ok 2#u8
  let i1 ← lift (UScalar.cast .U8 self.t)
  let i2 ← lift (UScalar.cast .U8 self.n)
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [all_live::params::place]: loop body 0:
    Source: 'all-live/src/params.rs' -/
@[rust_loop_body]
def _root_.all_live.params.place_loop.body
  (rows : Slice (Array Std.U64 14#usize)) (t : Std.U16) (n : Std.U16)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some a =>
    let a1 ← Slice.index_usize rows a
    let i ← Array.index_usize a1 0#usize
    let i1 ← lift (core.convert.num.FromU64U16.from t)
    if i = i1
    then
      let a2 ← Slice.index_usize rows a
      let i2 ← Array.index_usize a2 1#usize
      let i3 ← lift (core.convert.num.FromU64U16.from n)
      if i2 = i3
      then ok (cont (iter1, a))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [all_live::params::place]: loop 0:
    Source: 'all-live/src/params.rs' -/
@[rust_loop]
def _root_.all_live.params.place_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (Array Std.U64 14#usize)) (t : Std.U16) (n : Std.U16)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => params.place_loop.body rows t n iter1 at1)
    (iter, «at»)

/-- [all_live::params::place]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.place
  (rows : Slice (Array Std.U64 14#usize)) (t : Std.U16) (n : Std.U16) :
  Result Std.Usize
  := do
  let «at» := Slice.len rows
  let i := Slice.len rows
  params.place_loop { start := 0#usize, «end» := i } rows t n «at»

/-- [all_live::params::row]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.row
  (kind : params.Pieces) (r : Array Std.U64 14#usize)
  (table : alloc.vec.Vec Std.U64) :
  Result params.Row
  := do
  let i ← Array.index_usize r 0#usize
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 ← Array.index_usize r 1#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Array.index_usize r 8#usize
  let i5 ← lift (UScalar.hcast .I32 i4)
  let i6 ← Array.index_usize r 9#usize
  let i7 ← lift (UScalar.hcast .I32 i6)
  let i8 ← Array.index_usize r 10#usize
  let i9 ← lift (UScalar.hcast .I32 i8)
  let i10 ← Array.index_usize r 11#usize
  let i11 ← lift (UScalar.hcast .I32 i10)
  let i12 ← Array.index_usize r 12#usize
  let i13 ← lift (UScalar.hcast .I32 i12)
  let i14 ← Array.index_usize r 13#usize
  let i15 ← lift (UScalar.hcast .I32 i14)
  let i16 ← Array.index_usize r 2#usize
  let i17 ← Array.index_usize r 3#usize
  let i18 ← Array.index_usize r 4#usize
  let i19 ← lift (UScalar.cast .U32 i18)
  let i20 ← Array.index_usize r 5#usize
  let i21 ← Array.index_usize r 6#usize
  let i22 ← lift (UScalar.cast .Usize i21)
  let i23 ← Array.index_usize r 7#usize
  ok
    {
      kind,
      t := i1,
      n := i3,
      weights := (Array.make 5#usize [ i5, i7, i9, i11, i13 ]),
      dense := i15,
      variance := i16,
      bound := i17,
      bits := i19,
      hidden := i20,
      attempts := i22,
      cells := i23,
      table
    }

/-- [all_live::params::STOCK]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible]
def _root_.all_live.params.STOCK : Array (Array Std.U64 14#usize) 4#usize :=
  Array.make 4#usize [
    Array.make 14#usize [
      3#u64, 5#u64, 96523268#u64, 715#u64, 10#u64, 22596#u64, 13#u64, 20#u64,
      0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64
      ],
    Array.make 14#usize [
      4#u64, 7#u64, 74581976#u64, 798#u64, 10#u64, 23691#u64, 40#u64, 20#u64,
      0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64
      ],
    Array.make 14#usize [
      5#u64, 9#u64, 62471038#u64, 863#u64, 11#u64, 23976#u64, 129#u64, 20#u64,
      0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64
      ],
    Array.make 14#usize [
      7#u64, 10#u64, 59559441#u64, 989#u64, 11#u64, 24690#u64, 805#u64, 20#u64,
      0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64
      ]
    ]

/-- [all_live::params::NARROW]
    Source: 'all-live/src/params.rs' -/
@[global_simps, irreducible]
def _root_.all_live.params.NARROW : Array (Array Std.U64 14#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 14#usize [
      5#u64, 9#u64, 51101654#u64, 393#u64, 10#u64, 22589#u64, 8#u64, 20#u64,
      1#u64, 2#u64, 5#u64, 0#u64, 0#u64, 64#u64
      ],
    Array.make 14#usize [
      7#u64, 10#u64, 48613225#u64, 443#u64, 10#u64, 23283#u64, 17#u64, 20#u64,
      1#u64, 2#u64, 2#u64, 3#u64, 6#u64, 64#u64
      ],
    Array.make 14#usize [
      11#u64, 15#u64, 36278017#u64, 453#u64, 11#u64, 23773#u64, 63#u64, 20#u64,
      1#u64, 1#u64, 4#u64, 4#u64, 0#u64, 54#u64
      ],
    Array.make 14#usize [
      13#u64, 19#u64, 29393764#u64, 443#u64, 11#u64, 24188#u64, 106#u64,
      10#u64, 1#u64, 1#u64, 4#u64, 4#u64, 0#u64, 34#u64
      ],
    Array.make 14#usize [
      17#u64, 25#u64, 23337092#u64, 447#u64, 11#u64, 24868#u64, 374#u64,
      10#u64, 1#u64, 1#u64, 2#u64, 4#u64, 0#u64, 30#u64
      ]
    ]

/-- [all_live::params::{all_live::params::Row}::find]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.find
  (kind : params.Pieces) (t : Std.U16) (n : Std.U16) :
  Result (Option params.Row)
  := do
  match kind with
  | params.Pieces.Narrow =>
    let s ← lift (Array.to_slice params.NARROW)
    let «at» ← params.place s t n
    let s1 ← lift (Array.to_slice params.NARROW)
    let i := Slice.len s1
    if «at» < i
    then
      let a ← Array.index_usize params.NARROW «at»
      let v ← tables.narrow «at»
      let r ← params.row params.Pieces.Narrow a v
      ok (some r)
    else ok none
  | params.Pieces.Stock =>
    let s ← lift (Array.to_slice params.STOCK)
    let «at» ← params.place s t n
    let s1 ← lift (Array.to_slice params.STOCK)
    let i := Slice.len s1
    if «at» < i
    then
      let a ← Array.index_usize params.STOCK «at»
      let v ← tables.stock «at»
      let r ← params.row params.Pieces.Stock a v
      ok (some r)
    else ok none

/-- [all_live::params::{all_live::params::Row}::named]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.named (b : Slice Std.U8) : Result (Option params.Row) := do
  let i ← Slice.index_usize b 0#usize
  match i with
  | 1#uscalar =>
    let i1 ← Slice.index_usize b 1#usize
    let i2 ← core.convert.IntoFrom.into core.convert.FromU16U8 i1
    let i3 ← Slice.index_usize b 2#usize
    let i4 ← core.convert.IntoFrom.into core.convert.FromU16U8 i3
    params.Row.find params.Pieces.Narrow i2 i4
  | 2#uscalar =>
    let i1 ← Slice.index_usize b 1#usize
    let i2 ← core.convert.IntoFrom.into core.convert.FromU16U8 i1
    let i3 ← Slice.index_usize b 2#usize
    let i4 ← core.convert.IntoFrom.into core.convert.FromU16U8 i3
    params.Row.find params.Pieces.Stock i2 i4
  | _ => ok none

/-- [all_live::params::{impl core::clone::Clone for all_live::params::Pieces}::clone]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Pieces.Insts.CoreCloneClone.clone
  (self : params.Pieces) : Result params.Pieces := do
  ok self

/-- Trait implementation: [all_live::params::{impl core::clone::Clone for all_live::params::Pieces}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
def _root_.all_live.params.Pieces.Insts.CoreCloneClone : core.clone.Clone params.Pieces := {
  clone := params.Pieces.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [all_live::params::{impl core::marker::Copy for all_live::params::Pieces}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
def _root_.all_live.params.Pieces.Insts.CoreMarkerCopy : core.marker.Copy params.Pieces := {
  cloneInst := params.Pieces.Insts.CoreCloneClone
}

/-- Trait implementation: [all_live::params::{impl core::marker::StructuralPartialEq for all_live::params::Pieces}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
def _root_.all_live.params.Pieces.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Pieces := {
}

/-- Trait implementation: [all_live::params::{impl core::cmp::PartialEq<all_live::params::Pieces> for all_live::params::Pieces}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
impl_def params.Pieces.Insts.CoreCmpPartialEqPieces : core.cmp.PartialEq
  params.Pieces params.Pieces := {
  eq := params.Pieces.Insts.CoreCmpPartialEqPieces.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Pieces.Insts.CoreCmpPartialEqPieces
}

/-- [all_live::params::{impl core::cmp::Eq for all_live::params::Pieces}::assert_fields_are_eq]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Pieces.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Pieces) : Result Unit := do
  ok ()

/-- Trait implementation: [all_live::params::{impl core::cmp::Eq for all_live::params::Pieces}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
def _root_.all_live.params.Pieces.Insts.CoreCmpEq : core.cmp.Eq params.Pieces := {
  partialEqInst := params.Pieces.Insts.CoreCmpPartialEqPieces
  assert_fields_are_eq := params.Pieces.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [all_live::params::{impl core::fmt::Debug for all_live::params::Pieces}::fmt]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Pieces.Insts.CoreFmtDebug.fmt
  (self : params.Pieces) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | params.Pieces.Narrow => core.fmt.Formatter.write_str f (Rust.toStr "Narrow")
  | params.Pieces.Stock => core.fmt.Formatter.write_str f (Rust.toStr "Stock")

/-- Trait implementation: [all_live::params::{impl core::fmt::Debug for all_live::params::Pieces}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
def _root_.all_live.params.Pieces.Insts.CoreFmtDebug : core.fmt.Debug params.Pieces := {
  fmt := params.Pieces.Insts.CoreFmtDebug.fmt
}

/-- [all_live::params::{impl core::clone::Clone for all_live::params::Row}::clone]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  let p ← params.Pieces.Insts.CoreCloneClone.clone self.kind
  let i ← lift (core.clone.impls.CloneU16.clone self.t)
  let i1 ← lift (core.clone.impls.CloneU16.clone self.n)
  let a ← core.array.CloneArray.clone core.clone.CloneI32 self.weights
  let i2 ← lift (core.clone.impls.CloneI32.clone self.dense)
  let i3 ← lift (core.clone.impls.CloneU64.clone self.variance)
  let i4 ← lift (core.clone.impls.CloneU64.clone self.bound)
  let i5 ← lift (core.clone.impls.CloneU32.clone self.bits)
  let i6 ← lift (core.clone.impls.CloneU64.clone self.hidden)
  let i7 ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let i8 ← lift (core.clone.impls.CloneU64.clone self.cells)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.table
  ok
    {
      kind := p,
      t := i,
      n := i1,
      weights := a,
      dense := i2,
      variance := i3,
      bound := i4,
      bits := i5,
      hidden := i6,
      attempts := i7,
      cells := i8,
      table := v
    }

/-- Trait implementation: [all_live::params::{impl core::clone::Clone for all_live::params::Row}]
    Source: 'all-live/src/params.rs' -/
@[reducible]
def _root_.all_live.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- [all_live::params::{all_live::params::Row}::attempts]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.impl.attempts (self : params.Row) : Result Std.Usize := do
  ok self.attempts

/-- [all_live::params::{all_live::params::Row}::numbers]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.numbers
  (self : params.Row) : Result (Array Std.U64 5#usize) := do
  let i ← core.convert.IntoFrom.into core.convert.FromU64U32 self.bits
  ok
    (Array.make 5#usize [
      self.variance, self.bound, self.cells, i, self.hidden
      ])

/-- [all_live::params::{all_live::params::Row}::table]:
    Source: 'all-live/src/params.rs' -/
def _root_.all_live.params.Row.impl.table (self : params.Row) : Result (Slice Std.U64) := do
  ok (alloc.vec.Vec.deref self.table)

end all_live
