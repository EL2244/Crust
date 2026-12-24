-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::params::K2]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.K2 : Std.Usize := 6#usize

/-- [ogive::params::HALF_W]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ogive.params.HALF_W : Result Std.Usize := 128#usize * params.K2

/-- [ogive::params::{ogive::params::Row}::modulus]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.modulus (self : params.Row) : Result Std.U32 := do
  if self.grid = 0#u32
  then ok 1024#u32
  else 16#u32 * self.grid

/-- [ogive::params::SEED]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.SEED : Std.Usize := 48#usize

/-- [ogive::params::CELL]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.CELL : Std.U32 := 523776#u32

/-- [ogive::params::{impl core::cmp::PartialEq<ogive::params::Form> for ogive::params::Form}::eq]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Form.Insts.CoreCmpPartialEqForm.eq
  (self : params.Form) (other : params.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [ogive::params::L1]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.L1 : Std.Usize := 5#usize

/-- Trait implementation: [ogive::params::{impl core::cmp::PartialEq<ogive::params::Form> for ogive::params::Form}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
impl_def params.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  params.Form params.Form := {
  eq := params.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Form.Insts.CoreCmpPartialEqForm
}

/-- [ogive::params::BLOCK]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.BLOCK : Std.Usize := 64#usize

/-- [ogive::params::HALF_Z]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ogive.params.HALF_Z : Result Std.Usize := 128#usize * params.L1

/-- [ogive::params::PART]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ogive.params.PART : Result Std.Usize := do
  let i ← params.HALF_Z
  let i1 ← i * 20#usize
  i1 / 8#usize

/-- [ogive::params::P]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.P : Std.U32 := 1048573#u32

/-- [ogive::params::{impl core::clone::Clone for ogive::params::Pieces}::clone]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Pieces.Insts.CoreCloneClone.clone
  (self : params.Pieces) : Result params.Pieces := do
  ok self

/-- [ogive::params::{impl core::clone::Clone for ogive::params::Row}::clone]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  let i ← lift (core.clone.impls.CloneU8.clone self.number)
  let i1 ← lift (core.clone.impls.CloneU16.clone self.n)
  let p ← params.Pieces.Insts.CoreCloneClone.clone self.pieces
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.piece
  let i2 ← lift (core.clone.impls.CloneU64.clone self.v)
  let i3 ← lift (core.clone.impls.CloneU64.clone self.hid)
  let i4 ← lift (core.clone.impls.CloneU32.clone self.grid)
  let i5 ← lift (core.clone.impls.CloneU32.clone self.g)
  let i6 ← lift (core.clone.impls.CloneU32.clone self.bits)
  let i7 ← lift (core.clone.impls.CloneU32.clone self.a)
  let i8 ← lift (core.clone.impls.CloneU64.clone self.bnd)
  let i9 ← lift (core.clone.impls.CloneU64.clone self.level)
  let i10 ← lift (core.clone.impls.CloneU64.clone self.ln_mz)
  let i11 ← lift (core.clone.impls.CloneU64.clone self.nom)
  let i12 ← lift (core.clone.impls.CloneI64.clone self.tilt)
  let i13 ← lift (core.clone.impls.CloneI64.clone self.off)
  let i14 ← lift (core.clone.impls.CloneU32.clone self.nb)
  ok
    {
      number := i,
      n := i1,
      pieces := p,
      piece := a,
      v := i2,
      hid := i3,
      grid := i4,
      g := i5,
      bits := i6,
      a := i7,
      bnd := i8,
      level := i9,
      ln_mz := i10,
      nom := i11,
      tilt := i12,
      off := i13,
      nb := i14
    }

/-- [ogive::params::{impl core::clone::Clone for ogive::params::Form}::clone]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Form.Insts.CoreCloneClone.clone
  (self : params.Form) : Result params.Form := do
  ok self

/-- [ogive::params::{ogive::params::Row}::three]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.three (self : params.Row) : Result Bool := do
  ok (self.n != 0#u16)

/-- [ogive::params::kind]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.kind (variance : Std.U64) : Result params.Pieces := do
  if variance = 0#u64
  then ok params.Pieces.Stock
  else ok params.Pieces.Gaussian

/-- [ogive::params::pairs]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.pairs (x : Array Std.U64 11#usize) : Result params.Row := do
  let i ← Array.index_usize x 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Array.index_usize x 1#usize
  let p ← params.kind i2
  let i3 ← Array.index_usize x 1#usize
  let i4 ← Array.index_usize x 2#usize
  let i5 ← Array.index_usize x 3#usize
  let i6 ← Array.index_usize x 4#usize
  let i7 ← Array.index_usize x 5#usize
  let i8 ← lift (UScalar.cast .U32 i7)
  let i9 ← Array.index_usize x 6#usize
  let i10 ← Array.index_usize x 7#usize
  let i11 ← Array.index_usize x 8#usize
  let i12 ← lift (UScalar.hcast .I64 i11)
  let i13 ← Array.index_usize x 9#usize
  let i14 ← lift (UScalar.hcast .I64 i13)
  let i15 ← -. i14
  let i16 ← Array.index_usize x 10#usize
  let i17 ← lift (UScalar.cast .U32 i16)
  ok
    {
      number := i1,
      n := 0#u16,
      pieces := p,
      piece := (Array.make 2#usize [ i3, i4 ]),
      v := i5,
      hid := i6,
      grid := i8,
      g := 0#u32,
      bits := 0#u32,
      a := 0#u32,
      bnd := 0#u64,
      level := 0#u64,
      ln_mz := i9,
      nom := i10,
      tilt := i12,
      off := i15,
      nb := i17
    }

/-- [ogive::params::three]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.three (x : Array Std.U64 12#usize) : Result params.Row := do
  let i ← Array.index_usize x 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Array.index_usize x 1#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Array.index_usize x 2#usize
  let p ← params.kind i4
  let i5 ← Array.index_usize x 2#usize
  let i6 ← Array.index_usize x 3#usize
  let i7 ← Array.index_usize x 4#usize
  let i8 ← Array.index_usize x 5#usize
  let i9 ← Array.index_usize x 6#usize
  let i10 ← lift (UScalar.cast .U32 i9)
  let i11 ← Array.index_usize x 7#usize
  let i12 ← lift (UScalar.cast .U32 i11)
  let i13 ← Array.index_usize x 8#usize
  let i14 ← lift (UScalar.cast .U32 i13)
  let i15 ← Array.index_usize x 9#usize
  let i16 ← lift (UScalar.cast .U32 i15)
  let i17 ← Array.index_usize x 10#usize
  let i18 ← Array.index_usize x 11#usize
  ok
    {
      number := i1,
      n := i3,
      pieces := p,
      piece := (Array.make 2#usize [ i5, i6 ]),
      v := i7,
      hid := i8,
      grid := i10,
      g := i12,
      bits := i14,
      a := i16,
      bnd := i17,
      level := i18,
      ln_mz := 0#u64,
      nom := 0#u64,
      tilt := 0#i64,
      off := 0#i64,
      nb := 0#u32
    }

/-- [ogive::params::PAIRS]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ogive.params.PAIRS : Array (Array Std.U64 11#usize) 4#usize :=
  Array.make 4#usize [
    Array.make 11#usize [
      13#u64, 0#u64, 0#u64, 222800000#u64, 21372#u64, 0#u64, 6652000000#u64,
      18950000#u64, 32#u64, 32711544669#u64, 5#u64
      ],
    Array.make 11#usize [
      14#u64, 14689#u64, 557#u64, 210000000#u64, 20765#u64, 0#u64,
      4565000000#u64, 8840000#u64, 36#u64, 40888982674#u64, 6#u64
      ],
    Array.make 11#usize [
      15#u64, 0#u64, 0#u64, 222800000#u64, 21109#u64, 22#u64, 6652000000#u64,
      18950000#u64, 32#u64, 32711544669#u64, 5#u64
      ],
    Array.make 11#usize [
      16#u64, 14689#u64, 557#u64, 210000000#u64, 20494#u64, 24#u64,
      4565000000#u64, 8840000#u64, 36#u64, 40888982674#u64, 6#u64
      ]
    ]

/-- [ogive::params::THREE]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible]
def _root_.ogive.params.THREE : Array (Array Std.U64 12#usize) 12#usize :=
  Array.make 12#usize [
    Array.make 12#usize [
      1#u64, 3#u64, 0#u64, 0#u64, 129600000#u64, 20000#u64, 0#u64, 3#u64,
      6#u64, 2#u64, 781#u64, 1303#u64
      ],
    Array.make 12#usize [
      2#u64, 4#u64, 0#u64, 0#u64, 129600000#u64, 20000#u64, 0#u64, 3#u64,
      6#u64, 2#u64, 832#u64, 1381#u64
      ],
    Array.make 12#usize [
      3#u64, 5#u64, 0#u64, 0#u64, 129600000#u64, 20000#u64, 0#u64, 3#u64,
      6#u64, 2#u64, 877#u64, 1450#u64
      ],
    Array.make 12#usize [
      4#u64, 3#u64, 13994#u64, 571#u64, 123000000#u64, 19500#u64, 0#u64, 4#u64,
      7#u64, 2#u64, 566#u64, 919#u64
      ],
    Array.make 12#usize [
      5#u64, 4#u64, 13994#u64, 571#u64, 129600000#u64, 20000#u64, 0#u64, 3#u64,
      6#u64, 2#u64, 585#u64, 1005#u64
      ],
    Array.make 12#usize [
      6#u64, 5#u64, 13994#u64, 571#u64, 129600000#u64, 20000#u64, 0#u64, 3#u64,
      6#u64, 2#u64, 616#u64, 1052#u64
      ],
    Array.make 12#usize [
      7#u64, 3#u64, 0#u64, 0#u64, 133300000#u64, 20000#u64, 32#u64, 3#u64,
      6#u64, 2#u64, 769#u64, 1284#u64
      ],
    Array.make 12#usize [
      8#u64, 4#u64, 0#u64, 0#u64, 133300000#u64, 20000#u64, 32#u64, 3#u64,
      6#u64, 2#u64, 820#u64, 1362#u64
      ],
    Array.make 12#usize [
      9#u64, 5#u64, 0#u64, 0#u64, 133300000#u64, 20000#u64, 32#u64, 3#u64,
      6#u64, 2#u64, 864#u64, 1430#u64
      ],
    Array.make 12#usize [
      10#u64, 3#u64, 13994#u64, 571#u64, 126800000#u64, 19500#u64, 32#u64,
      4#u64, 7#u64, 2#u64, 558#u64, 907#u64
      ],
    Array.make 12#usize [
      11#u64, 4#u64, 13994#u64, 571#u64, 126800000#u64, 19500#u64, 32#u64,
      3#u64, 6#u64, 2#u64, 592#u64, 1015#u64
      ],
    Array.make 12#usize [
      12#u64, 5#u64, 13994#u64, 571#u64, 126800000#u64, 19500#u64, 32#u64,
      3#u64, 6#u64, 2#u64, 623#u64, 1062#u64
      ]
    ]

/-- [ogive::params::{ogive::params::Row}::find]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.find (number : Std.U8) : Result (Option params.Row) := do
  let «at» ← lift (core.convert.num.FromUsizeU8.from number)
  if «at» >= 1#usize
  then
    let s ← lift (Array.to_slice params.THREE)
    let i := Slice.len s
    if «at» <= i
    then
      let i1 ← «at» - 1#usize
      let a ← Array.index_usize params.THREE i1
      let r ← params.three a
      ok (some r)
    else
      let s1 ← lift (Array.to_slice params.THREE)
      let i1 := Slice.len s1
      if «at» > i1
      then
        let s2 ← lift (Array.to_slice params.THREE)
        let i2 := Slice.len s2
        let s3 ← lift (Array.to_slice params.PAIRS)
        let i3 := Slice.len s3
        let i4 ← i2 + i3
        if «at» <= i4
        then
          let i5 ← «at» - 1#usize
          let s4 ← lift (Array.to_slice params.THREE)
          let i6 := Slice.len s4
          let i7 ← i5 - i6
          let a ← Array.index_usize params.PAIRS i7
          let r ← params.pairs a
          ok (some r)
        else ok none
      else ok none
  else
    let s ← lift (Array.to_slice params.THREE)
    let i := Slice.len s
    if «at» > i
    then
      let s1 ← lift (Array.to_slice params.THREE)
      let i1 := Slice.len s1
      let s2 ← lift (Array.to_slice params.PAIRS)
      let i2 := Slice.len s2
      let i3 ← i1 + i2
      if «at» <= i3
      then
        let i4 ← «at» - 1#usize
        let s3 ← lift (Array.to_slice params.THREE)
        let i5 := Slice.len s3
        let i6 ← i4 - i5
        let a ← Array.index_usize params.PAIRS i6
        let r ← params.pairs a
        ok (some r)
      else ok none
    else ok none

/-- [ogive::params::{impl core::cmp::PartialEq<ogive::params::Pieces> for ogive::params::Pieces}::eq]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Pieces.Insts.CoreCmpPartialEqPieces.eq
  (self : params.Pieces) (other : params.Pieces) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [ogive::params::PLACES]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.PLACES : Std.Usize := 64#usize

/-- [ogive::params::SLOTS]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.SLOTS : Std.Usize := 8#usize

/-- [ogive::params::POOL]
    Source: 'ogive/src/params.rs' -/
@[global_simps, irreducible] def _root_.ogive.params.POOL : Std.Usize := 4096#usize

/-- Trait implementation: [ogive::params::{impl core::clone::Clone for ogive::params::Form}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Form.Insts.CoreCloneClone : core.clone.Clone params.Form := {
  clone := params.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::params::{impl core::marker::Copy for ogive::params::Form}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Form.Insts.CoreMarkerCopy : core.marker.Copy params.Form := {
  cloneInst := params.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [ogive::params::{impl core::marker::StructuralPartialEq for ogive::params::Form}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Form := {
}

/-- [ogive::params::{impl core::cmp::Eq for ogive::params::Form}::assert_fields_are_eq]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::params::{impl core::cmp::Eq for ogive::params::Form}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Form.Insts.CoreCmpEq : core.cmp.Eq params.Form := {
  partialEqInst := params.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := params.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [ogive::params::{impl core::clone::Clone for ogive::params::Pieces}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Pieces.Insts.CoreCloneClone : core.clone.Clone params.Pieces := {
  clone := params.Pieces.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::params::{impl core::marker::Copy for ogive::params::Pieces}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Pieces.Insts.CoreMarkerCopy : core.marker.Copy params.Pieces := {
  cloneInst := params.Pieces.Insts.CoreCloneClone
}

/-- Trait implementation: [ogive::params::{impl core::marker::StructuralPartialEq for ogive::params::Pieces}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Pieces.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Pieces := {
}

/-- Trait implementation: [ogive::params::{impl core::cmp::PartialEq<ogive::params::Pieces> for ogive::params::Pieces}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
impl_def params.Pieces.Insts.CoreCmpPartialEqPieces : core.cmp.PartialEq
  params.Pieces params.Pieces := {
  eq := params.Pieces.Insts.CoreCmpPartialEqPieces.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Pieces.Insts.CoreCmpPartialEqPieces
}

/-- [ogive::params::{impl core::cmp::Eq for ogive::params::Pieces}::assert_fields_are_eq]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Pieces.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Pieces) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::params::{impl core::cmp::Eq for ogive::params::Pieces}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Pieces.Insts.CoreCmpEq : core.cmp.Eq params.Pieces := {
  partialEqInst := params.Pieces.Insts.CoreCmpPartialEqPieces
  assert_fields_are_eq := params.Pieces.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [ogive::params::{impl core::clone::Clone for ogive::params::Row}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::params::{impl core::marker::StructuralPartialEq for ogive::params::Row}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Row.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Row := {
}

/-- [ogive::params::{impl core::cmp::PartialEq<ogive::params::Row> for ogive::params::Row}::eq]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.Insts.CoreCmpPartialEqRow.eq
  (self : params.Row) (other : params.Row) : Result Bool := do
  if self.number = other.number
  then
    if self.n = other.n
    then
      if self.v = other.v
      then
        if self.hid = other.hid
        then
          if self.grid = other.grid
          then
            if self.g = other.g
            then
              if self.bits = other.bits
              then
                if self.a = other.a
                then
                  if self.bnd = other.bnd
                  then
                    if self.level = other.level
                    then
                      if self.ln_mz = other.ln_mz
                      then
                        if self.nom = other.nom
                        then
                          if self.tilt = other.tilt
                          then
                            if self.off = other.off
                            then
                              if self.nb = other.nb
                              then
                                let b ←
                                  params.Pieces.Insts.CoreCmpPartialEqPieces.eq
                                    self.pieces other.pieces
                                if b
                                then
                                  core.array.equality.PartialEqArray.eq
                                    core.cmp.PartialEqU64 self.piece
                                    other.piece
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
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [ogive::params::{impl core::cmp::PartialEq<ogive::params::Row> for ogive::params::Row}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
impl_def params.Row.Insts.CoreCmpPartialEqRow : core.cmp.PartialEq params.Row
  params.Row := {
  eq := params.Row.Insts.CoreCmpPartialEqRow.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Row.Insts.CoreCmpPartialEqRow
}

/-- [ogive::params::{impl core::cmp::Eq for ogive::params::Row}::assert_fields_are_eq]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Row) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::params::{impl core::cmp::Eq for ogive::params::Row}]
    Source: 'ogive/src/params.rs' -/
@[reducible]
def _root_.ogive.params.Row.Insts.CoreCmpEq : core.cmp.Eq params.Row := {
  partialEqInst := params.Row.Insts.CoreCmpPartialEqRow
  assert_fields_are_eq := params.Row.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ogive::params::{ogive::params::Row}::number]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.impl.number (self : params.Row) : Result Std.U8 := do
  ok self.number

/-- [ogive::params::{ogive::params::Row}::pieces]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.impl.pieces (self : params.Row) : Result params.Pieces := do
  ok self.pieces

/-- [ogive::params::{ogive::params::Row}::on_grid]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.on_grid (self : params.Row) : Result Bool := do
  ok (self.grid != 0#u32)

/-- [ogive::params::{ogive::params::Row}::circle]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.circle (self : params.Row) : Result Std.Usize := do
  1#usize <<< self.bits

/-- [ogive::params::{ogive::params::Row}::lo]:
    Source: 'ogive/src/params.rs' -/
def _root_.ogive.params.Row.lo (self : params.Row) : Result Std.U32 := do
  self.a <<< self.g

end ogive
