-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::params::DEGREE]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.DEGREE : Std.Usize := 256#usize

/-- [glaze_lasting_samples::params::COLUMNS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.COLUMNS : Std.Usize := 20#usize

/-- [glaze_lasting_samples::params::STEP]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.STEP : Std.U32 := 11#u32

/-- [glaze_lasting_samples::params::LARGEST]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.LARGEST : Std.I64 := 1024#i64

/-- [glaze_lasting_samples::params::CHUNK]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.CHUNK : Std.Usize := 28#usize

/-- [glaze_lasting_samples::params::SHIFTS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.SHIFTS : Std.Usize := 256#usize

/-- [glaze_lasting_samples::params::STRIDE]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.STRIDE : Std.Usize := 97#usize

/-- [glaze_lasting_samples::params::MARGIN]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.MARGIN : Std.I64 := 47000000000#i64

/-- [glaze_lasting_samples::params::DIFFERENCE_BITS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.DIFFERENCE_BITS : Std.U32 := 14#u32

/-- [glaze_lasting_samples::params::LONG_BITS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.LONG_BITS : Std.U32 := 24#u32

/-- [glaze_lasting_samples::params::HASHED]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.HASHED : Std.Usize := 5#usize

/-- [glaze_lasting_samples::params::TOSSED]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.TOSSED : Std.Usize := 2#usize

/-- [glaze_lasting_samples::params::OWN_LANES]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.OWN_LANES : Std.Usize := 4#usize

/-- [glaze_lasting_samples::params::MOST_GROUPS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.MOST_GROUPS : Std.Usize := 64#usize

/-- [glaze_lasting_samples::params::MOST_PARTIES]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.MOST_PARTIES : Std.Usize := 32#usize

/-- [glaze_lasting_samples::params::MOST_SETUPS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.MOST_SETUPS : Result Std.U64 := 1#u64 <<< 10#i32

/-- [glaze_lasting_samples::params::TIE_LANES]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.TIE_LANES : Std.Usize := 12#usize

/-- [glaze_lasting_samples::params::TIE_BITS]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.TIE_BITS : Std.U32 := 24#u32

/-- [glaze_lasting_samples::params::BASE]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.params.BASE : Std.Usize := 216#usize

/-- [glaze_lasting_samples::params::times]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.times
  (x : Std.U64) (k : Std.U32) : Result moulin_mpc.ring.int192.I192 := do
  let i ← moulin_mpc.ring.int192.I192.pow2 k
  moulin_mpc.ring.int192.I192.mul_u64 i x

/-- [glaze_lasting_samples::params::LIFT]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.LIFT : glaze_lasting.params.Chain :=
  { draws := 13#usize, extra := moulin_mpc.ring.int192.I192.ZERO }

/-- [glaze_lasting_samples::params::TIE]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.TIE : glaze_lasting.params.Chain :=
  { draws := 18#usize, extra := moulin_mpc.ring.int192.I192.ZERO }

/-- [glaze_lasting_samples::params::OWN]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.OWN : glaze_lasting.params.Chain :=
  { draws := 1#usize, extra := moulin_mpc.ring.int192.I192.ZERO }

/-- [glaze_lasting_samples::params::LEAF]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.LEAF : Result glaze_lasting.params.Chain := do
  let i ← params.times 10#u64 0#u32
  ok { draws := 1#usize, extra := i }

/-- [glaze_lasting_samples::params::ERROR]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.ERROR : Result glaze_lasting.params.Chain := do
  let i ← params.times 70400#u64 0#u32
  ok { draws := 6#usize, extra := i }

/-- [glaze_lasting_samples::params::DITHER]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.DITHER : Result glaze_lasting.params.Chain := do
  let i ← params.times 305000000#u64 0#u32
  ok { draws := 11#usize, extra := i }

/-- [glaze_lasting_samples::params::product_bits]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.product_bits (signers : Std.Usize) : Result Std.U32 := do
  let i ← 15#usize * signers
  let i1 ← core.num.Usize.ilog2 i
  let i2 ← 40#u32 + i1
  let i3 ← i2 + 1#u32
  let i4 ← lift (UScalar.cast_fromBool .U32 (signers = 2#usize))
  let i5 ← i3 + i4
  let i6 ← lift (UScalar.cast_fromBool .U32 (signers = 4#usize))
  i5 + i6

/-- [glaze_lasting_samples::params::{impl core::clone::Clone for glaze_lasting_samples::params::Form}::clone]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.Insts.CoreCloneClone.clone
  (self : params.Form) : Result params.Form := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::params::{impl core::clone::Clone for glaze_lasting_samples::params::Form}]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.params.Form.Insts.CoreCloneClone : core.clone.Clone params.Form := {
  clone := params.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::params::{impl core::marker::Copy for glaze_lasting_samples::params::Form}]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.params.Form.Insts.CoreMarkerCopy : core.marker.Copy params.Form := {
  cloneInst := params.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_samples::params::{impl core::marker::StructuralPartialEq for glaze_lasting_samples::params::Form}]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.params.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Form := {
}

/-- [glaze_lasting_samples::params::{impl core::cmp::PartialEq<glaze_lasting_samples::params::Form> for glaze_lasting_samples::params::Form}::eq]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.Insts.CoreCmpPartialEqForm.eq
  (self : params.Form) (other : params.Form) : Result Bool := do
  if self.number = other.number
  then
    if self.rank = other.rank
    then
      if self.own = other.own
      then
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
          self.depths other.depths
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_lasting_samples::params::{impl core::cmp::PartialEq<glaze_lasting_samples::params::Form> for glaze_lasting_samples::params::Form}]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.params.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq params.Form
  params.Form := {
  eq := params.Form.Insts.CoreCmpPartialEqForm.eq
}

/-- [glaze_lasting_samples::params::{impl core::cmp::Eq for glaze_lasting_samples::params::Form}::assert_fields_are_eq]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_samples::params::{impl core::cmp::Eq for glaze_lasting_samples::params::Form}]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.params.Form.Insts.CoreCmpEq : core.cmp.Eq params.Form := {
  partialEqInst := params.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := params.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::SAMPLES]
    Source: 'glaze/lasting-samples/src/params.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.params.Form.SAMPLES : params.Form :=
  {
    number := 2#u8,
    rank := 32#usize,
    own := 39#usize,
    depths := (Array.make 2#usize [ 6#usize, 5#usize ])
  }

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::rank]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.impl.rank (self : params.Form) : Result Std.Usize := do
  ok self.rank

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::own]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.impl.own (self : params.Form) : Result Std.Usize := do
  ok self.own

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::long]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.long (self : params.Form) : Result Std.Usize := do
  params.DEGREE * self.own

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::depths]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.impl.depths
  (self : params.Form) : Result (Array Std.Usize 2#usize) := do
  ok self.depths

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::digit]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.digit (self : params.Form) : Result Std.Usize := do
  let i ← Array.index_usize self.depths 0#usize
  let i1 ← Array.index_usize self.depths 1#usize
  i + i1

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::keyed]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.keyed (self : params.Form) : Result Std.Usize := do
  params.DEGREE * self.rank

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::dealt]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.dealt (self : params.Form) : Result Std.Usize := do
  let i ← self.rank + 1#usize
  let i1 ← self.rank * i
  let i2 ← i1 / 2#usize
  let i3 ← self.rank + i2
  params.DEGREE * i3

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::bytes]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.bytes
  (self : params.Form) : Result (Array Std.U8 5#usize) := do
  let i ← lift (UScalar.cast .U8 self.rank)
  let i1 ← lift (UScalar.cast .U8 self.own)
  let i2 ← Array.index_usize self.depths 0#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let i4 ← Array.index_usize self.depths 1#usize
  let i5 ← lift (UScalar.cast .U8 i4)
  ok (Array.make 5#usize [ self.number, i, i1, i3, i5 ])

/-- [glaze_lasting_samples::params::{glaze_lasting_samples::params::Form}::read]:
    Source: 'glaze/lasting-samples/src/params.rs' -/
def _root_.glaze_lasting_samples.params.Form.read (bytes : Slice Std.U8) : Result (Option params.Form) := do
  let a ← params.Form.bytes params.Form.SAMPLES
  let b ← Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 bytes a
  if b
  then ok (some params.Form.SAMPLES)
  else ok none

end glaze_lasting_samples
