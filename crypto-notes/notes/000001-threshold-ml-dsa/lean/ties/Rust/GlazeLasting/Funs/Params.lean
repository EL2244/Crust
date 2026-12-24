-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLasting.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLasting.Ext
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::params::DEGREE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.DEGREE : Std.Usize := 256#usize

/-- [glaze_lasting::params::WIDTH]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.WIDTH : Std.Usize := 12#usize

/-- [glaze_lasting::params::COLUMNS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.COLUMNS : Std.Usize := 31#usize

/-- [glaze_lasting::params::OPENED]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.OPENED : Result Std.Usize := do
  let i ← 2#usize * params.WIDTH
  i - 1#usize

/-- [glaze_lasting::params::FREE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.FREE : Result Std.Usize := do let i ← params.OPENED
                                                              i - 1#usize

/-- [glaze_lasting::params::GAPS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.GAPS : Result Std.Usize := do let i ← params.FREE
                                                              params.COLUMNS - i

/-- [glaze_lasting::params::MOST_SLOTS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.MOST_SLOTS : Std.Usize := 16384#usize

/-- [glaze_lasting::params::MOST_GROUPS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.MOST_GROUPS : Std.Usize := 64#usize

/-- [glaze_lasting::params::MOST_PARTIES]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.MOST_PARTIES : Std.Usize := 32#usize

/-- [glaze_lasting::params::MOST_SETUPS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.MOST_SETUPS : Result Std.U64 := 1#u64 <<< 10#i32

/-- [glaze_lasting::params::MASKS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.MASKS : Std.Usize := 48#usize

/-- [glaze_lasting::params::CUT]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.CUT : Std.U32 := 57#u32

/-- [glaze_lasting::params::SAMPLE_BITS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.SAMPLE_BITS : Result Std.U32 := 132#u32 - params.CUT

/-- [glaze_lasting::params::Z_BITS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.Z_BITS : Std.U32 := 73#u32

/-- [glaze_lasting::params::TIE_LANES]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.TIE_LANES : Std.Usize := 12#usize

/-- [glaze_lasting::params::TIE_BITS]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.TIE_BITS : Std.U32 := 24#u32

/-- [glaze_lasting::params::BASE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.params.BASE : Std.Usize := 216#usize

/-- [glaze_lasting::params::{impl core::clone::Clone for glaze_lasting::params::Chain}::clone]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Chain.Insts.CoreCloneClone.clone
  (self : params.Chain) : Result params.Chain := do
  ok self

/-- Trait implementation: [glaze_lasting::params::{impl core::clone::Clone for glaze_lasting::params::Chain}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Chain.Insts.CoreCloneClone : core.clone.Clone params.Chain := {
  clone := params.Chain.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::params::{impl core::marker::Copy for glaze_lasting::params::Chain}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Chain.Insts.CoreMarkerCopy : core.marker.Copy params.Chain := {
  cloneInst := params.Chain.Insts.CoreCloneClone
}

/-- [glaze_lasting::params::times]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.times
  (x : Std.U64) (k : Std.U32) : Result moulin_mpc.ring.int192.I192 := do
  let i ← moulin_mpc.ring.int192.I192.pow2 k
  moulin_mpc.ring.int192.I192.mul_u64 i x

/-- [glaze_lasting::params::NOISE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.NOISE : Result params.Chain := do
  let i ← params.times 185#u64 42#u32
  ok { draws := 18#usize, extra := i }

/-- [glaze_lasting::params::PROJECTION]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.PROJECTION : Result params.Chain := do
  let i ← params.times 185#u64 56#u32
  ok { draws := 23#usize, extra := i }

/-- [glaze_lasting::params::PRODUCT]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.PRODUCT : Result params.Chain := do
  let i ← params.times 190#u64 114#u32
  ok { draws := 44#usize, extra := i }

/-- [glaze_lasting::params::LANE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.LANE : Result params.Chain := do
  let i ← params.times 208#u64 99#u32
  ok { draws := 39#usize, extra := i }

/-- [glaze_lasting::params::LIFT]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.LIFT : params.Chain :=
  { draws := 13#usize, extra := moulin_mpc.ring.int192.I192.ZERO }

/-- [glaze_lasting::params::TIE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.TIE : params.Chain :=
  { draws := 18#usize, extra := moulin_mpc.ring.int192.I192.ZERO }

/-- [glaze_lasting::params::BETA_Z]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.BETA_Z : Result moulin_mpc.ring.int192.I192 :=
  params.times 36#u64 140#u32

/-- [glaze_lasting::params::LANE_BOUND]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.LANE_BOUND : Result moulin_mpc.ring.int192.I192 :=
  params.times 1#u64 114#u32

/-- [glaze_lasting::params::product_bits]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.product_bits (signers : Std.Usize) : Result Std.U32 := do
  let i ← 15#usize * signers
  let i1 ← core.num.Usize.ilog2 i
  let i2 ← 40#u32 + i1
  let i3 ← i2 + 1#u32
  let i4 ← lift (UScalar.cast_fromBool .U32 (signers = 2#usize))
  let i5 ← i3 + i4
  let i6 ← lift (UScalar.cast_fromBool .U32 (signers = 4#usize))
  i5 + i6

/-- [glaze_lasting::params::{impl core::clone::Clone for glaze_lasting::params::Form}::clone]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.Insts.CoreCloneClone.clone
  (self : params.Form) : Result params.Form := do
  ok self

/-- Trait implementation: [glaze_lasting::params::{impl core::clone::Clone for glaze_lasting::params::Form}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Form.Insts.CoreCloneClone : core.clone.Clone params.Form := {
  clone := params.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::params::{impl core::marker::Copy for glaze_lasting::params::Form}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Form.Insts.CoreMarkerCopy : core.marker.Copy params.Form := {
  cloneInst := params.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting::params::{impl core::marker::StructuralPartialEq for glaze_lasting::params::Form}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Form := {
}

/-- [glaze_lasting::params::{impl core::cmp::PartialEq<glaze_lasting::params::Form> for glaze_lasting::params::Form}::eq]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.Insts.CoreCmpPartialEqForm.eq
  (self : params.Form) (other : params.Form) : Result Bool := do
  if self.number = other.number
  then
    if self.rank = other.rank
    then ok (self.digit = other.digit)
    else ok false
  else ok false

/-- Trait implementation: [glaze_lasting::params::{impl core::cmp::PartialEq<glaze_lasting::params::Form> for glaze_lasting::params::Form}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq params.Form
  params.Form := {
  eq := params.Form.Insts.CoreCmpPartialEqForm.eq
}

/-- [glaze_lasting::params::{impl core::cmp::Eq for glaze_lasting::params::Form}::assert_fields_are_eq]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting::params::{impl core::cmp::Eq for glaze_lasting::params::Form}]
    Source: 'glaze/lasting/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting.params.Form.Insts.CoreCmpEq : core.cmp.Eq params.Form := {
  partialEqInst := params.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := params.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::LATE]
    Source: 'glaze/lasting/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.params.Form.LATE : params.Form :=
  { number := 1#u8, rank := 32#usize, digit := 11#usize }

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::rank]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.impl.rank (self : params.Form) : Result Std.Usize := do
  ok self.rank

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::digit]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.impl.digit (self : params.Form) : Result Std.Usize := do
  ok self.digit

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::keyed]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.keyed (self : params.Form) : Result Std.Usize := do
  params.DEGREE * self.rank

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::dealt]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.dealt (self : params.Form) : Result Std.Usize := do
  let i ← self.rank + 1#usize
  let i1 ← self.rank * i
  let i2 ← i1 / 2#usize
  let i3 ← self.rank + i2
  params.DEGREE * i3

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::rows]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.rows (self : params.Form) : Result Std.Usize := do
  let i ← params.Form.keyed self
  core.num.Usize.div_ceil i params.WIDTH

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::bytes]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.bytes
  (self : params.Form) : Result (Array Std.U8 3#usize) := do
  let i ← lift (UScalar.cast .U8 self.rank)
  let i1 ← lift (UScalar.cast .U8 self.digit)
  ok (Array.make 3#usize [ self.number, i, i1 ])

/-- [glaze_lasting::params::{glaze_lasting::params::Form}::read]:
    Source: 'glaze/lasting/src/params.rs' -/
def _root_.glaze_lasting.params.Form.read (bytes : Slice Std.U8) : Result (Option params.Form) := do
  let a ← params.Form.bytes params.Form.LATE
  let b ← Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 bytes a
  if b
  then ok (some params.Form.LATE)
  else ok none

end glaze_lasting
