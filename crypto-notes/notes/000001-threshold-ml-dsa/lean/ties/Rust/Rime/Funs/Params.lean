-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Sets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::params::{rime::params::Suite}::form]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.form (self : params.Suite) : Result params.Form := do
  match self with
  | params.Suite.Masked65 => ok params.Form.Masked
  | params.Suite.Flags65 => ok params.Form.Flags
  | params.Suite.Masked87 => ok params.Form.Masked
  | params.Suite.Flags87 => ok params.Form.Flags
  | params.Suite.Gaussian65 => ok params.Form.Masked
  | params.Suite.Gaussian87 => ok params.Form.Masked
  | params.Suite.Estimates65 => ok params.Form.Flags
  | params.Suite.Estimates87 => ok params.Form.Flags
  | params.Suite.Open65 => ok params.Form.Open
  | params.Suite.Stamped87 => ok params.Form.Stamped
  | params.Suite.Seeded65 => ok params.Form.Flags
  | params.Suite.Seeded87 => ok params.Form.Flags
  | params.Suite.Plain87 => ok params.Form.Plain
  | params.Suite.Clear65 => ok params.Form.Clear
  | params.Suite.Clear87 => ok params.Form.Clear
  | params.Suite.Shaped65 => ok params.Form.Masked
  | params.Suite.Shaped87 => ok params.Form.Masked
  | params.Suite.ShapedFlags65 => ok params.Form.Flags
  | params.Suite.ShapedFlags87 => ok params.Form.Flags

/-- [rime::params::{rime::params::Row}::form]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.form (self : params.Row) : Result params.Form := do
  params.Suite.form self.suite

/-- [rime::params::{rime::params::Suite}::shaped]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.shaped (self : params.Suite) : Result Bool := do
  match self with
  | params.Suite.Masked65 => ok false
  | params.Suite.Flags65 => ok false
  | params.Suite.Masked87 => ok false
  | params.Suite.Flags87 => ok false
  | params.Suite.Gaussian65 => ok false
  | params.Suite.Gaussian87 => ok false
  | params.Suite.Estimates65 => ok false
  | params.Suite.Estimates87 => ok false
  | params.Suite.Open65 => ok false
  | params.Suite.Stamped87 => ok false
  | params.Suite.Seeded65 => ok false
  | params.Suite.Seeded87 => ok false
  | params.Suite.Plain87 => ok false
  | params.Suite.Clear65 => ok false
  | params.Suite.Clear87 => ok false
  | params.Suite.Shaped65 => ok true
  | params.Suite.Shaped87 => ok true
  | params.Suite.ShapedFlags65 => ok true
  | params.Suite.ShapedFlags87 => ok true

/-- [rime::params::{rime::params::Suite}::set]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.set (self : params.Suite) : Result Std.U8 := do
  match self with
  | params.Suite.Masked65 => ok 65#u8
  | params.Suite.Flags65 => ok 65#u8
  | params.Suite.Masked87 => ok 87#u8
  | params.Suite.Flags87 => ok 87#u8
  | params.Suite.Gaussian65 => ok 65#u8
  | params.Suite.Gaussian87 => ok 87#u8
  | params.Suite.Estimates65 => ok 65#u8
  | params.Suite.Estimates87 => ok 87#u8
  | params.Suite.Open65 => ok 65#u8
  | params.Suite.Stamped87 => ok 87#u8
  | params.Suite.Seeded65 => ok 65#u8
  | params.Suite.Seeded87 => ok 87#u8
  | params.Suite.Plain87 => ok 87#u8
  | params.Suite.Clear65 => ok 65#u8
  | params.Suite.Clear87 => ok 87#u8
  | params.Suite.Shaped65 => ok 65#u8
  | params.Suite.Shaped87 => ok 87#u8
  | params.Suite.ShapedFlags65 => ok 65#u8
  | params.Suite.ShapedFlags87 => ok 87#u8

/-- [rime::params::{impl core::cmp::PartialEq<rime::params::Form> for rime::params::Form}::eq]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Form.Insts.CoreCmpPartialEqForm.eq
  (self : params.Form) (other : params.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [rime::params::{rime::params::Row}::bits]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.bits (self : params.Row) : Result Std.U32 := do
  let f ← params.Row.form self
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
  if b
  then
    let i ← lift (core.convert.num.FromU32U16.from self.t)
    let i1 ← 1023#u32 * i
    let i2 ← lift (core.num.U32.leading_zeros i1)
    core.num.U32.BITS - i2
  else ok 10#u32

/-- [rime::params::{rime::params::Row}::part_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.part_len (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.bits self
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← 32#usize * i1
  i2 * self.level.k

/-- [rime::params::clear_weight]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.clear_weight
  (d : Std.U64) (holders : Std.U16) (rank : Std.Usize) : Result Std.I32 := do
  if rank >= 2#usize
  then ok 0#i32
  else
    let carriers ← if holders < 2#u16
                   then ok 1#i32
                   else ok 2#i32
    let i ← lift (UScalar.hcast .I32 d)
    i / carriers

/-- [rime::params::{rime::params::Row}::weight]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.weight
  (self : params.Row) (i : Std.U16) (s : Std.U16) (c : Std.U16) :
  Result Std.I32
  := do
  let i1 ← lift (~~~ c)
  let holders ← lift (s &&& i1)
  let b ← sets.has holders i
  if b
  then
    let f ← params.Row.form self
    let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
    if b1
    then
      let i2 ← sets.place holders i
      ok (core.convert.num.FromI32Bool.from (i2 = 0#usize))
    else
      let f1 ← params.Row.form self
      let b2 ← params.Form.Insts.CoreCmpPartialEqForm.eq f1 params.Form.Clear
      if b2
      then
        let i2 ← sets.size holders
        let i3 ← sets.place holders i
        params.clear_weight self.d i2 i3
      else
        let i2 ← lift (UScalar.hcast .I32 self.d)
        let i3 ← sets.size holders
        let i4 ← lift (UScalar.hcast .I32 i3)
        i2 / i4
  else ok 0#i32

/-- Trait implementation: [rime::params::{impl core::cmp::PartialEq<rime::params::Form> for rime::params::Form}]
    Source: 'rime/src/params.rs' -/
@[reducible]
impl_def params.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  params.Form params.Form := {
  eq := params.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Form.Insts.CoreCmpPartialEqForm
}

/-- [rime::params::{rime::params::Row}::at]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.at
  (self : params.Row) (s : Std.U16) (i : Std.U16) : Result Std.Usize := do
  let i1 ← sets.place s i
  let i2 := alloc.vec.Vec.len self.places
  i1 % i2

/-- [rime::params::{rime::params::Suite}::stock]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.stock (self : params.Suite) : Result Bool := do
  match self with
  | params.Suite.Masked65 => ok true
  | params.Suite.Flags65 => ok true
  | params.Suite.Masked87 => ok true
  | params.Suite.Flags87 => ok true
  | params.Suite.Gaussian65 => ok false
  | params.Suite.Gaussian87 => ok false
  | params.Suite.Estimates65 => ok false
  | params.Suite.Estimates87 => ok false
  | params.Suite.Open65 => ok false
  | params.Suite.Stamped87 => ok false
  | params.Suite.Seeded65 => ok true
  | params.Suite.Seeded87 => ok true
  | params.Suite.Plain87 => ok false
  | params.Suite.Clear65 => ok true
  | params.Suite.Clear87 => ok true
  | params.Suite.Shaped65 => ok true
  | params.Suite.Shaped87 => ok true
  | params.Suite.ShapedFlags65 => ok true
  | params.Suite.ShapedFlags87 => ok true

/-- [rime::params::IDENTITY]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime.params.IDENTITY : Std.Usize := 2592#usize

/-- [rime::params::{rime::params::Suite}::seeded]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.seeded (self : params.Suite) : Result Bool := do
  match self with
  | params.Suite.Masked65 => ok false
  | params.Suite.Flags65 => ok false
  | params.Suite.Masked87 => ok false
  | params.Suite.Flags87 => ok false
  | params.Suite.Gaussian65 => ok false
  | params.Suite.Gaussian87 => ok false
  | params.Suite.Estimates65 => ok true
  | params.Suite.Estimates87 => ok true
  | params.Suite.Open65 => ok false
  | params.Suite.Stamped87 => ok false
  | params.Suite.Seeded65 => ok true
  | params.Suite.Seeded87 => ok true
  | params.Suite.Plain87 => ok false
  | params.Suite.Clear65 => ok false
  | params.Suite.Clear87 => ok false
  | params.Suite.Shaped65 => ok false
  | params.Suite.Shaped87 => ok false
  | params.Suite.ShapedFlags65 => ok false
  | params.Suite.ShapedFlags87 => ok false

/-- [rime::params::{rime::params::Row}::keys]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.keys (self : params.Row) : Result Std.Usize := do
  let b ← params.Suite.seeded self.suite
  if b
  then ok 0#usize
  else
    let f ← params.Row.form self
    let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
    if b1
    then ok 1#usize
    else ok (core.convert.num.FromUsizeU16.from self.n)

/-- [rime::params::{rime::params::Row}::ids_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.ids_len
  (self : params.Row) (j : Std.U16) : Result Std.Usize := do
  let b ← params.Suite.seeded self.suite
  if b
  then
    let v ← sets.dealt self.t self.n j
    let i := alloc.vec.Vec.len v
    64#usize * i
  else
    let f ← params.Row.form self
    let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
    if b1
    then 64#usize + params.IDENTITY
    else
      let i ← self.n - j
      let i1 ← i + 1#u16
      let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
      64#usize * i2

/-- [rime::params::{rime::params::Row}::all_ids_len]: loop body 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.Row.all_ids_len_loop.body
  (self : params.Row) (iter : core.ops.range.Range Std.U16) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done len)
  | some j =>
    let i ← params.Row.ids_len self j
    let len1 ← len + i
    ok (cont (iter1, len1))

/-- [rime::params::{rime::params::Row}::all_ids_len]: loop 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.Row.all_ids_len_loop
  (iter : core.ops.range.Range Std.U16) (self : params.Row) (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => params.Row.all_ids_len_loop.body self iter1 len1)
    (iter, len)

/-- [rime::params::{rime::params::Row}::all_ids_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.all_ids_len
  (self : params.Row) (n : Std.U16) : Result Std.Usize := do
  let i ← n + 1#u16
  params.Row.all_ids_len_loop { start := 1#u16, «end» := i } self 0#usize

/-- [rime::params::{rime::params::Row}::image_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.image_len (self : params.Row) : Result Std.Usize := do
  736#usize * self.level.k

/-- [rime::params::{rime::params::Row}::public_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.public_len (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.image_len self
  let v ← sets.pieces self.t self.n
  let i1 := alloc.vec.Vec.len v
  let i2 ← i * i1
  let i3 ← 96#usize + i2
  let i4 ← params.Row.all_ids_len self self.n
  i3 + i4

/-- [rime::params::{rime::params::Row}::secret_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.secret_len (self : params.Row) : Result Std.Usize := do
  let i ← params.Row.keys self
  let v ← sets.held self.t self.n 1#u16
  let i1 := alloc.vec.Vec.len v
  let i2 ← i + i1
  32#usize * i2

/-- [rime::params::SIGNATURE]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime.params.SIGNATURE : Std.Usize := 4627#usize

/-- [rime::params::{impl core::clone::Clone for rime::params::Place}::clone]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Place.Insts.CoreCloneClone.clone
  (self : params.Place) : Result params.Place := do
  ok self

/-- Trait implementation: [rime::params::{impl core::clone::Clone for rime::params::Place}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Place.Insts.CoreCloneClone : core.clone.Clone params.Place := {
  clone := params.Place.Insts.CoreCloneClone.clone
}

/-- [rime::params::{impl core::clone::Clone for rime::params::Suite}::clone]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.Insts.CoreCloneClone.clone
  (self : params.Suite) : Result params.Suite := do
  ok self

/-- [rime::params::{impl core::clone::Clone for rime::params::Level}::clone]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Level.Insts.CoreCloneClone.clone
  (self : params.Level) : Result params.Level := do
  ok self

/-- [rime::params::{impl core::clone::Clone for rime::params::Row}::clone]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  let s ← params.Suite.Insts.CoreCloneClone.clone self.suite
  let b ← lift (core.clone.impls.CloneBool.clone self.bound)
  let b1 ← lift (core.clone.impls.CloneBool.clone self.wanted)
  let l ← params.Level.Insts.CoreCloneClone.clone self.level
  let i ← lift (core.clone.impls.CloneU16.clone self.t)
  let i1 ← lift (core.clone.impls.CloneU16.clone self.n)
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.piece
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let i3 ← lift (core.clone.impls.CloneU64.clone self.hidden)
  let i4 ← lift (core.clone.impls.CloneI64.clone self.tilt)
  let i5 ← lift (core.clone.impls.CloneI64.clone self.off)
  let i6 ← lift (core.clone.impls.CloneI64.clone self.filter)
  let i7 ← lift (core.clone.impls.CloneU64.clone self.d)
  let v ←
    alloc.vec.CloneVec.clone params.Place.Insts.CoreCloneClone self.places
  let a1 ← core.array.CloneArray.clone core.clone.CloneI64 self.estimate
  let a2 ← core.array.CloneArray.clone core.clone.CloneU64 self.wide
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.bases
  let a3 ← core.array.CloneArray.clone core.clone.CloneUsize self.modes
  let a4 ← core.array.CloneArray.clone core.clone.CloneI64 self.shape
  ok
    {
      suite := s,
      bound := b,
      wanted := b1,
      level := l,
      t := i,
      n := i1,
      piece := a,
      attempts := i2,
      hidden := i3,
      tilt := i4,
      off := i5,
      filter := i6,
      d := i7,
      places := v,
      estimate := a1,
      wide := a2,
      bases := v1,
      modes := a3,
      shape := a4
    }

/-- [rime::params::{rime::params::Row}::z]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.z (self : params.Row) («at» : Std.Usize) : Result Std.U64 := do
  let i ← 64#u64 * self.d
  let i1 ← i * self.d
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
      self.places «at»
  i1 * p.v

/-- [rime::params::find]: loop body 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.find_loop.body
  {W : Std.Usize} (table : Slice (Array Std.I64 W)) (t : Std.U16) (n : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (found : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let a1 ← Slice.index_usize table a
    let i ← Array.index_usize a1 0#usize
    let i1 ← lift (UScalar.hcast .I64 t)
    if i = i1
    then
      let a2 ← Slice.index_usize table a
      let i2 ← Array.index_usize a2 1#usize
      let i3 ← lift (UScalar.hcast .I64 n)
      if i2 = i3
      then ok (cont (iter1, o))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [rime::params::find]: loop 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.find_loop
  {W : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.I64 W)) (t : Std.U16) (n : Std.U16)
  (found : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, found1) => params.find_loop.body table t n iter1 found1)
    (iter, found)

/-- [rime::params::find]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.find
  {W : Std.Usize} (table : Slice (Array Std.I64 W)) (t : Std.U16) (n : Std.U16)
  :
  Result (Option Std.Usize)
  := do
  let i := Slice.len table
  params.find_loop { start := 0#usize, «end» := i } table t n none

/-- [rime::params::lcm]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.lcm (m : Std.U64) : Result Std.U64 := do
  match m with
  | 1#uscalar => ok 1#u64
  | 2#uscalar => ok 2#u64
  | 3#uscalar => ok 6#u64
  | 4#uscalar => ok 12#u64
  | _ => ok 60#u64

/-- [rime::params::ML_DSA_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.ML_DSA_87 : params.Level :=
  {
    k := 8#usize,
    l := 7#usize,
    eta := 2#i32,
    tau := 60#usize,
    hash := 64#usize,
    spread := 208860#i128,
    cap := 5#i64,
    filter := 3042#i64
  }

/-- [rime::params::ML_DSA_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.ML_DSA_65 : params.Level :=
  {
    k := 6#usize,
    l := 5#usize,
    eta := 4#i32,
    tau := 49#usize,
    hash := 48#usize,
    spread := 112896#i128,
    cap := 4#i64,
    filter := 2048#i64
  }

/-- [rime::params::basic]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.basic
  (suite : params.Suite) (x : Slice Std.I64) : Result params.Row := do
  let i ← params.Suite.set suite
  let level ← if i = 65#u8
              then ok params.ML_DSA_65
              else ok params.ML_DSA_87
  let i1 ← Slice.index_usize x 0#usize
  let t ← lift (IScalar.hcast .U16 i1)
  let i2 ← Slice.index_usize x 1#usize
  let n ← lift (IScalar.hcast .U16 i2)
  let i3 ← Slice.index_usize x 5#usize
  let v ← lift (IScalar.hcast .U64 i3)
  let i4 ← Slice.index_usize x 7#usize
  let ln_m ← lift (IScalar.hcast .U64 i4)
  let i5 ← Slice.index_usize x 8#usize
  let nom ← lift (IScalar.hcast .U64 i5)
  let i6 ← Slice.index_usize x 11#usize
  let i7 ← lift (IScalar.hcast .U32 i6)
  let i8 ← Slice.index_usize x 2#usize
  let i9 ← lift (IScalar.hcast .U64 i8)
  let i10 ← Slice.index_usize x 3#usize
  let i11 ← lift (IScalar.hcast .U64 i10)
  let i12 ← Slice.index_usize x 4#usize
  let i13 ← lift (IScalar.hcast .Usize i12)
  let i14 ← Slice.index_usize x 6#usize
  let i15 ← lift (IScalar.hcast .U64 i14)
  let i16 ← Slice.index_usize x 9#usize
  let i17 ← Slice.index_usize x 10#usize
  let i18 ← n - t
  let i19 ← i18 + 1#u16
  let i20 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 t i19
  let i21 ← lift (UScalar.cast .U64 i20)
  let i22 ← params.lcm i21
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [
         { v, ln_m, nom, nb := i7, ceiling := 0#u64, forcing := 0#u64 }
         ] : Array params.Place 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a := Array.repeat 7#usize 0#i64
  let a1 := Array.repeat 4#usize 0#u64
  let a2 := Array.repeat 2#usize 0#usize
  let a3 := Array.repeat 5#usize 0#i64
  ok
    {
      suite,
      bound := false,
      wanted := false,
      level,
      t,
      n,
      piece := (Array.make 2#usize [ i9, i11 ]),
      attempts := i13,
      hidden := i15,
      tilt := i16,
      off := i17,
      filter := level.filter,
      d := i22,
      places := ret,
      estimate := a,
      wide := a1,
      bases := (alloc.vec.Vec.new Std.U8),
      modes := a2,
      shape := a3
    }

/-- [rime::params::open]: loop body 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.open_loop.body
  (x : Array Std.I64 32#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec params.Place) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    params.Place)) (alloc.vec.Vec params.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let i ← 6#usize * m
    let i1 ← 8#usize + i
    let i2 ← 6#usize * m
    let i3 ← 14#usize + i2
    let p ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) x
        { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize p 0#usize
    if i4 != 0#i64
    then
      let i5 ← Slice.index_usize p 0#usize
      let v1 ← lift (IScalar.hcast .U64 i5)
      let i6 ← Slice.index_usize p 1#usize
      let ln_m ← lift (IScalar.hcast .U64 i6)
      let i7 ← Slice.index_usize p 2#usize
      let nom ← lift (IScalar.hcast .U64 i7)
      let i8 ← Slice.index_usize p 4#usize
      let ceiling ← lift (IScalar.hcast .U64 i8)
      let i9 ← Slice.index_usize p 3#usize
      let i10 ← lift (IScalar.hcast .U32 i9)
      let i11 ← Slice.index_usize p 5#usize
      let i12 ← lift (IScalar.hcast .U64 i11)
      let i13 ← i12 <<< 48#i32
      let v2 ←
        alloc.vec.Vec.push v
          ({ v := v1, ln_m, nom, nb := i10, ceiling, forcing := i13 } :
          params.Place)
      ok (cont (iter1, v2))
    else ok (cont (iter1, v))

/-- [rime::params::open]: loop 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.open_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 32#usize)
  (v : alloc.vec.Vec params.Place) :
  Result (alloc.vec.Vec params.Place)
  := do
  loop
    (fun (iter1, v1) => params.open_loop.body x iter1 v1)
    (iter, v)

/-- [rime::params::open]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.open (x : Array Std.I64 32#usize) : Result params.Row := do
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 2#usize
  let i3 ← Array.index_usize x 3#usize
  let i4 ← Array.index_usize x 4#usize
  let i5 ← Array.index_usize x 5#usize
  let i6 ← Array.index_usize x 6#usize
  let i7 ← Array.index_usize x 7#usize
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        i, i1, i2, i3, i4, 0#i64, i5, 0#i64, 0#i64, i6, i7, 0#i64
        ]))
  let row ← params.basic params.Suite.Open65 s
  let v ←
    params.open_loop { start := 0#usize, «end» := 4#usize } x
      (alloc.vec.Vec.new params.Place)
  ok { row with d := 1#u64, places := v }

/-- [rime::params::shaped]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.shaped
  (suite : params.Suite) (x : Array Std.I64 13#usize) : Result params.Row := do
  let f ← params.Suite.form suite
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Flags
  let k ←
    if b
    then Array.index_usize x 3#usize
    else Array.index_usize x 2#usize
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 4#usize
  let i3 ← Array.index_usize x 5#usize
  let i4 ← Array.index_usize x 7#usize
  let i5 ← Array.index_usize x 12#usize
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        i, i1, 0#i64, 0#i64, k, i2, i3, 0#i64, i4, 0#i64, 0#i64, i5
        ]))
  let row ← params.basic suite s
  let i6 ← Array.index_usize x 8#usize
  let i7 ← Array.index_usize x 9#usize
  let i8 ← Array.index_usize x 6#usize
  let i9 ← Array.index_usize x 10#usize
  let i10 ← Array.index_usize x 11#usize
  ok { row with shape := (Array.make 5#usize [ i6, i7, i8, i9, i10 ]) }

/-- [rime::params::clear]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.clear
  (suite : params.Suite) (x : Array Std.I64 13#usize) : Result params.Row := do
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 2#usize
  let i3 ← Array.index_usize x 4#usize
  let i4 ← Array.index_usize x 5#usize
  let i5 ← Array.index_usize x 6#usize
  let i6 ← Array.index_usize x 7#usize
  let i7 ← Array.index_usize x 8#usize
  let i8 ← Array.index_usize x 9#usize
  let i9 ← Array.index_usize x 10#usize
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        i, i1, 0#i64, 0#i64, i2, i3, i4, i5, i6, i7, i8, i9
        ]))
  let row ← params.basic suite s
  let i10 ← lift (core.convert.num.FromU64Bool.from (row.n > row.t))
  let i11 ← 1#u64 + i10
  let i12 ← Array.index_usize x 2#usize
  let i13 ← lift (IScalar.hcast .Usize i12)
  let i14 ← Array.index_usize x 3#usize
  let i15 ← lift (IScalar.hcast .Usize i14)
  let i16 ← Array.index_usize x 11#usize
  let (p, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      params.Place) row.places 0#usize
  let i17 ← lift (IScalar.hcast .U64 i16)
  let i18 ← Array.index_usize x 12#usize
  let i19 ← lift (IScalar.hcast .U64 i18)
  let i20 ← i19 <<< 48#i32
  let v := index_mut_back { p with ceiling := i17 }
  let (p1, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      params.Place) v 0#usize
  let v1 := index_mut_back1 { p1 with forcing := i20 }
  ok
    {
      row
        with
        d := i11, places := v1, modes := (Array.make 2#usize [ i13, i15 ])
    }

/-- [rime::params::with_columns]: loop body 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.with_columns_loop0.body
  (x : Array Std.I64 23#usize) (count : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if count < 6#usize
  then
    let i ← 17#usize + count
    let i1 ← Array.index_usize x i
    if i1 != 0#i64
    then let count1 ← count + 1#usize
         ok (cont count1)
    else ok (done count)
  else ok (done count)

/-- [rime::params::with_columns]: loop 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.with_columns_loop0
  (x : Array Std.I64 23#usize) (count : Std.Usize) : Result Std.Usize := do
  loop
    (fun count1 => params.with_columns_loop0.body x count1)
    count

/-- [rime::params::with_columns]: loop body 1:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.with_columns_loop1.body
  (x : Array Std.I64 23#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i ← c % count
    let i1 ← 17#usize + i
    let i2 ← Array.index_usize x i1
    let i3 ← lift (IScalar.hcast .U8 i2)
    let v1 ← alloc.vec.Vec.push v i3
    ok (cont (iter1, v1))

/-- [rime::params::with_columns]: loop 1:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.with_columns_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 23#usize)
  (v : alloc.vec.Vec Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => params.with_columns_loop1.body x count iter1 v1)
    (iter, v)

/-- [rime::params::with_columns]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.with_columns
  (suite : params.Suite) (x : Array Std.I64 23#usize) : Result params.Row := do
  let s ← lift (Array.to_slice x)
  let row ← params.basic suite s
  let i ← Array.index_usize x 12#usize
  let i1 ← Array.index_usize x 13#usize
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← Array.index_usize x 14#usize
  let i4 ← lift (IScalar.hcast .U64 i3)
  let i5 ← Array.index_usize x 15#usize
  let i6 ← lift (IScalar.hcast .U64 i5)
  let i7 ← Array.index_usize x 16#usize
  let i8 ← lift (IScalar.hcast .U64 i7)
  let count ← params.with_columns_loop0 x 0#usize
  let i9 ← 8#usize * count
  let v ←
    params.with_columns_loop1 { start := 0#usize, «end» := i9 } x row.bases
      count
  ok
    {
      row
        with
        filter := i,
        wide := (Array.make 4#usize [ i2, i4, i6, i8 ]),
        bases := v
    }

/-- [rime::params::with_estimates]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.with_estimates
  (suite : params.Suite) (x : Array Std.I64 19#usize) : Result params.Row := do
  let s ← lift (Array.to_slice x)
  let row ← params.basic suite s
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut row.estimate)
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I64)) x
      { start := 12#usize }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyI64 s1 s2
  let a := to_slice_mut_back s3
  ok { row with estimate := a }

/-- [rime::params::flags_first]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.flags_first
  (suite : params.Suite) (x : Array Std.I64 13#usize) : Result params.Row := do
  let s ← lift (Array.to_slice x)
  let row ← params.basic suite s
  let i ← Array.index_usize x 12#usize
  let i1 ← lift (IScalar.hcast .Usize i)
  ok { row with attempts := i1 }

/-- [rime::params::CLEAR_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.CLEAR_87 : Array (Array Std.I64 13#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 13#usize [
      2#i64, 2#i64, 9#i64, 4#i64, 194400000#i64, 19999#i64, 4255000000#i64,
      8484000#i64, 32#i64, (-35083440358)#i64, 4#i64, 14500000#i64, 45492#i64
      ],
    Array.make 13#usize [
      2#i64, 3#i64, 10#i64, 5#i64, 199400000#i64, 20248#i64, 19570000000#i64,
      42420000#i64, 32#i64, (-35750234031)#i64, 5#i64, 73150000#i64, 43299#i64
      ],
    Array.make 13#usize [
      2#i64, 4#i64, 11#i64, 5#i64, 201900000#i64, 20371#i64, 21750000000#i64,
      50900000#i64, 32#i64, (-36238786560)#i64, 6#i64, 88370000#i64, 41378#i64
      ],
    Array.make 13#usize [
      2#i64, 5#i64, 12#i64, 5#i64, 204500000#i64, 20498#i64, 23760000000#i64,
      59390000#i64, 32#i64, (-36509369500)#i64, 6#i64, 103500000#i64, 39735#i64
      ],
    Array.make 13#usize [
      3#i64, 3#i64, 18#i64, 7#i64, 139600000#i64, 20870#i64, 3651000000#i64,
      8484000#i64, 32#i64, (-35197256991)#i64, 4#i64, 14550000#i64, 41287#i64
      ],
    Array.make 13#usize [
      3#i64, 4#i64, 26#i64, 10#i64, 144900000#i64, 21247#i64, 18670000000#i64,
      50900000#i64, 32#i64, (-36213016757)#i64, 6#i64, 88490000#i64, 36549#i64
      ],
    Array.make 13#usize [
      3#i64, 5#i64, 38#i64, 14#i64, 148400000#i64, 21493#i64, 23440000000#i64,
      76350000#i64, 32#i64, (-36710159221)#i64, 6#i64, 133700000#i64, 31501#i64
      ],
    Array.make 13#usize [
      4#i64, 4#i64, 38#i64, 15#i64, 111300000#i64, 21623#i64, 3301000000#i64,
      8484000#i64, 32#i64, (-35304631174)#i64, 4#i64, 14590000#i64, 37864#i64
      ],
    Array.make 13#usize [
      4#i64, 5#i64, 78#i64, 29#i64, 116700000#i64, 22117#i64, 18500000000#i64,
      59390000#i64, 32#i64, (-36626407359)#i64, 6#i64, 104000000#i64, 30663#i64
      ],
    Array.make 13#usize [
      5#i64, 5#i64, 86#i64, 32#i64, 93400000#i64, 22247#i64, 3061000000#i64,
      8484000#i64, 32#i64, (-35337917170)#i64, 4#i64, 14620000#i64, 34876#i64
      ]
    ]

/-- [rime::params::CLEAR_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.CLEAR_65 : Array (Array Std.I64 13#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 13#usize [
      2#i64, 2#i64, 12#i64, 5#i64, 222800000#i64, 21372#i64, 6652000000#i64,
      18950000#i64, 32#i64, (-32711544669)#i64, 5#i64, 29240000#i64, 39194#i64
      ],
    Array.make 13#usize [
      2#i64, 3#i64, 15#i64, 6#i64, 225500000#i64, 21498#i64, 30570000000#i64,
      98850000#i64, 32#i64, (-31857919919)#i64, 6#i64, 150500000#i64, 36175#i64
      ],
    Array.make 13#usize [
      2#i64, 4#i64, 17#i64, 7#i64, 228200000#i64, 21623#i64, 34090000000#i64,
      118700000#i64, 32#i64, (-32546188428)#i64, 7#i64, 182700000#i64,
      33838#i64
      ],
    Array.make 13#usize [
      2#i64, 5#i64, 19#i64, 8#i64, 230900000#i64, 21748#i64, 37150000000#i64,
      138400000#i64, 32#i64, (-32667521254)#i64, 7#i64, 213400000#i64,
      31977#i64
      ],
    Array.make 13#usize [
      3#i64, 3#i64, 31#i64, 12#i64, 161200000#i64, 22369#i64, 5749000000#i64,
      18950000#i64, 32#i64, (-32810328916)#i64, 5#i64, 29350000#i64, 34120#i64
      ],
    Array.make 13#usize [
      3#i64, 4#i64, 49#i64, 19#i64, 166900000#i64, 22748#i64, 29580000000#i64,
      118700000#i64, 32#i64, (-32387274638)#i64, 7#i64, 182600000#i64,
      28558#i64
      ],
    Array.make 13#usize [
      3#i64, 5#i64, 84#i64, 31#i64, 170700000#i64, 22997#i64, 37280000000#i64,
      178000000#i64, 30#i64, (-30487825351)#i64, 7#i64, 274400000#i64,
      23014#i64
      ],
    Array.make 13#usize [
      4#i64, 4#i64, 83#i64, 31#i64, 128000000#i64, 23116#i64, 5206000000#i64,
      19770000#i64, 34#i64, (-33694018438)#i64, 5#i64, 30180000#i64, 29973#i64
      ],
    Array.make 13#usize [
      4#i64, 5#i64, 220#i64, 80#i64, 133900000#i64, 23621#i64, 29440000000#i64,
      144200000#i64, 32#i64, (-31197568697)#i64, 7#i64, 218200000#i64,
      21937#i64
      ],
    Array.make 13#usize [
      5#i64, 5#i64, 244#i64, 89#i64, 107200000#i64, 23747#i64, 4839000000#i64,
      19770000#i64, 34#i64, (-33711198307)#i64, 5#i64, 30250000#i64, 26526#i64
      ]
    ]

/-- [rime::params::SHAPED_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.SHAPED_87 : Array (Array Std.I64 13#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 13#usize [
      2#i64, 2#i64, 8#i64, 4#i64, 194300000#i64, 19994#i64, 340100000#i64,
      134700#i64, 319#i64, 52#i64, 2759516487#i64, 21152713932#i64, 4#i64
      ],
    Array.make 13#usize [
      2#i64, 3#i64, 9#i64, 4#i64, 194300000#i64, 19994#i64, 384900000#i64,
      673300#i64, 285#i64, 47#i64, 3661459619#i64, 22022444810#i64, 5#i64
      ],
    Array.make 13#usize [
      2#i64, 4#i64, 10#i64, 5#i64, 196800000#i64, 20119#i64, 421400000#i64,
      808000#i64, 262#i64, 43#i64, 4198330531#i64, 22473416376#i64, 6#i64
      ],
    Array.make 13#usize [
      2#i64, 5#i64, 11#i64, 5#i64, 199300000#i64, 20243#i64, 454900000#i64,
      942600#i64, 244#i64, 40#i64, 4735201443#i64, 23192823398#i64, 6#i64
      ],
    Array.make 13#usize [
      3#i64, 3#i64, 16#i64, 7#i64, 136100000#i64, 20617#i64, 410200000#i64,
      134700#i64, 267#i64, 44#i64, 2942052597#i64, 20433306910#i64, 4#i64
      ],
    Array.make 13#usize [
      3#i64, 4#i64, 22#i64, 9#i64, 141300000#i64, 20992#i64, 502100000#i64,
      808000#i64, 222#i64, 36#i64, 4348654387#i64, 22494891212#i64, 6#i64
      ],
    Array.make 13#usize [
      3#i64, 5#i64, 30#i64, 12#i64, 146600000#i64, 21367#i64, 590700000#i64,
      10240000#i64, 191#i64, 31#i64, 5164698173#i64, 23686744637#i64, 8#i64
      ],
    Array.make 13#usize [
      4#i64, 4#i64, 33#i64, 13#i64, 108600000#i64, 21372#i64, 463000000#i64,
      134700#i64, 259#i64, 43#i64, 3532610600#i64, 22129818992#i64, 4#i64
      ],
    Array.make 13#usize [
      4#i64, 5#i64, 61#i64, 23#i64, 113900000#i64, 21862#i64, 611600000#i64,
      942600#i64, 185#i64, 30#i64, 4681514352#i64, 23085449216#i64, 6#i64
      ],
    Array.make 13#usize [
      5#i64, 5#i64, 68#i64, 25#i64, 91100000#i64, 21987#i64, 508900000#i64,
      134700#i64, 237#i64, 39#i64, 3511135764#i64, 22484153794#i64, 4#i64
      ]
    ]

/-- [rime::params::SHAPED_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.SHAPED_65 : Array (Array Std.I64 13#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 13#usize [
      2#i64, 2#i64, 11#i64, 5#i64, 222700000#i64, 21367#i64, 459600000#i64,
      336300#i64, 239#i64, 38#i64, 3543348019#i64, 21861383536#i64, 5#i64
      ],
    Array.make 13#usize [
      2#i64, 3#i64, 13#i64, 6#i64, 225400000#i64, 21493#i64, 517200000#i64,
      1682000#i64, 215#i64, 34#i64, 4617089843#i64, 23429046599#i64, 6#i64
      ],
    Array.make 13#usize [
      2#i64, 4#i64, 15#i64, 6#i64, 228100000#i64, 21619#i64, 567400000#i64,
      2018000#i64, 198#i64, 31#i64, 5357971701#i64, 24438363914#i64, 7#i64
      ],
    Array.make 13#usize [
      2#i64, 5#i64, 16#i64, 7#i64, 230800000#i64, 21743#i64, 612000000#i64,
      2354000#i64, 184#i64, 25#i64, 5927054868#i64, 26124138577#i64, 7#i64
      ],
    Array.make 13#usize [
      3#i64, 3#i64, 26#i64, 10#i64, 157400000#i64, 22112#i64, 551800000#i64,
      336300#i64, 201#i64, 32#i64, 3607772528#i64, 22054657064#i64, 5#i64
      ],
    Array.make 13#usize [
      3#i64, 4#i64, 40#i64, 15#i64, 163100000#i64, 22496#i64, 677700000#i64,
      2018000#i64, 167#i64, 27#i64, 5315022028#i64, 24255827804#i64, 7#i64
      ],
    Array.make 13#usize [
      3#i64, 5#i64, 59#i64, 22#i64, 166800000#i64, 22741#i64, 803300000#i64,
      25560000#i64, 142#i64, 23#i64, 6023691632#i64, 24910810316#i64, 9#i64
      ],
    Array.make 13#usize [
      4#i64, 4#i64, 65#i64, 24#i64, 125100000#i64, 22864#i64, 625300000#i64,
      336300#i64, 179#i64, 24#i64, 3908420239#i64, 23837068492#i64, 5#i64
      ],
    Array.make 13#usize [
      4#i64, 5#i64, 150#i64, 55#i64, 133800000#i64, 23612#i64, 821300000#i64,
      2354000#i64, 140#i64, 19#i64, 5927054868#i64, 26328149524#i64, 7#i64
      ],
    Array.make 13#usize [
      5#i64, 5#i64, 171#i64, 63#i64, 104800000#i64, 23493#i64, 690100000#i64,
      336300#i64, 164#i64, 22#i64, 4015794421#i64, 24492051005#i64, 5#i64
      ]
    ]

/-- [rime::params::OPEN_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.OPEN_65 : Array (Array Std.I64 32#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 32#usize [
      2#i64, 2#i64, 14689#i64, 557#i64, 9#i64, 20765#i64, 36#i64,
      (-40888982674)#i64, 210000000#i64, 4547400000#i64, 8840000#i64, 6#i64,
      14404000#i64, 45753#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64
      ],
    Array.make 32#usize [
      2#i64, 3#i64, 13998#i64, 552#i64, 11#i64, 21033#i64, 34#i64,
      (-40380000000)#i64, 240400000#i64, 6992200000#i64, 17250000#i64, 6#i64,
      28761000#i64, 39923#i64, 190800000#i64, 4396800000#i64, 8623000#i64,
      6#i64, 14399000#i64, 44418#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 32#usize [
      2#i64, 4#i64, 13852#i64, 552#i64, 12#i64, 21194#i64, 34#i64,
      (-40410000000)#i64, 258700000#i64, 8896600000#i64, 25770000#i64, 7#i64,
      42965000#i64, 36232#i64, 179300000#i64, 4264500000#i64, 8587000#i64,
      6#i64, 14352000#i64, 43733#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 32#usize [
      2#i64, 5#i64, 13994#i64, 571#i64, 14#i64, 21109#i64, 34#i64,
      (-40450000000)#i64, 259000000#i64, 10459000000#i64, 35210000#i64, 7#i64,
      58735000#i64, 32370#i64, 175400000#i64, 4287400000#i64, 8801000#i64,
      6#i64, 14720000#i64, 43036#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 32#usize [
      3#i64, 3#i64, 14270#i64, 557#i64, 17#i64, 21702#i64, 36#i64,
      (-40901049006)#i64, 151400000#i64, 3881300000#i64, 8737000#i64, 6#i64,
      14275000#i64, 41850#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64
      ],
    Array.make 32#usize [
      3#i64, 4#i64, 14109#i64, 588#i64, 31#i64, 22214#i64, 34#i64,
      (-40650000000)#i64, 185700000#i64, 7848300000#i64, 26970000#i64, 7#i64,
      45207000#i64, 30279#i64, 162200000#i64, 5985000000#i64, 17980000#i64,
      6#i64, 30171000#i64, 33444#i64, 128800000#i64, 3766900000#i64,
      8989000#i64, 6#i64, 15118000#i64, 38556#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64
      ],
    Array.make 32#usize [
      3#i64, 5#i64, 16377#i64, 599#i64, 52#i64, 22609#i64, 34#i64,
      (-40750000000)#i64, 210900000#i64, 12396000000#i64, 57890000#i64, 7#i64,
      97075000#i64, 21781#i64, 167400000#i64, 7802900000#i64, 28950000#i64,
      7#i64, 48630000#i64, 27375#i64, 116100000#i64, 3746100000#i64,
      9648000#i64, 6#i64, 16268000#i64, 35922#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64
      ],
    Array.make 32#usize [
      4#i64, 4#i64, 14052#i64, 557#i64, 36#i64, 22467#i64, 36#i64,
      (-40897845931)#i64, 120600000#i64, 3492900000#i64, 8683000#i64, 6#i64,
      14220000#i64, 38548#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64
      ],
    Array.make 32#usize [
      4#i64, 5#i64, 16377#i64, 599#i64, 125#i64, 23254#i64, 34#i64,
      (-40650000000)#i64, 155600000#i64, 8777300000#i64, 38600000#i64, 7#i64,
      64796000#i64, 21917#i64, 141300000#i64, 7241900000#i64, 28950000#i64,
      7#i64, 48641000#i64, 24227#i64, 123500000#i64, 5526100000#i64,
      19300000#i64, 7#i64, 32475000#i64, 27504#i64, 98000000#i64,
      3478700000#i64, 9648000#i64, 6#i64, 16283000#i64, 32963#i64
      ],
    Array.make 32#usize [
      5#i64, 5#i64, 14306#i64, 581#i64, 81#i64, 23108#i64, 36#i64,
      (-40619952429)#i64, 101200000#i64, 3283000000#i64, 8972000#i64, 6#i64,
      14674000#i64, 35302#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64,
      0#i64
      ]
    ]

/-- [rime::params::PLAIN_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.PLAIN_87 : Array (Array Std.I64 23#usize) 12#usize :=
  Array.make 12#usize [
    Array.make 23#usize [
      2#i64, 2#i64, 261#i64, 112#i64, 6#i64, 127079525#i64, 18957#i64,
      1734544019#i64, 1820000#i64, 99159#i64, 1459618#i64, 4#i64, 2048#i64,
      965922633#i64, 26831194#i64, 17589#i64, 484#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 3#i64, 261#i64, 112#i64, 6#i64, 145547650#i64, 19110#i64,
      8626108532#i64, 9097000#i64, 85692#i64, 1573913#i64, 6#i64, 2048#i64,
      1120572410#i64, 17508954#i64, 23480#i64, 380#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 4#i64, 277#i64, 112#i64, 7#i64, 131618574#i64, 19214#i64,
      9059401214#i64, 10960000#i64, 104020#i64, 1579156#i64, 6#i64, 2048#i64,
      978667521#i64, 27185219#i64, 17602#i64, 484#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 5#i64, 295#i64, 112#i64, 7#i64, 148281719#i64, 19297#i64,
      10407526118#i64, 12840000#i64, 89834#i64, 1579156#i64, 6#i64, 2048#i64,
      1164528110#i64, 18195762#i64, 23843#i64, 385#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 6#i64, 311#i64, 112#i64, 8#i64, 133605194#i64, 19395#i64,
      10639847360#i64, 14730000#i64, 108076#i64, 1584399#i64, 6#i64, 2048#i64,
      1022313081#i64, 28397595#i64, 17900#i64, 492#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 7#i64, 325#i64, 112#i64, 8#i64, 141548374#i64, 19473#i64,
      11636227548#i64, 16620000#i64, 93727#i64, 1584504#i64, 6#i64, 2048#i64,
      894938943#i64, 24859425#i64, 18215#i64, 501#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 8#i64, 277#i64, 112#i64, 9#i64, 134328032#i64, 19539#i64,
      11904085719#i64, 18270000#i64, 112779#i64, 1581253#i64, 6#i64, 2048#i64,
      1083045298#i64, 30084601#i64, 18298#i64, 504#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      3#i64, 3#i64, 261#i64, 112#i64, 11#i64, 81248826#i64, 19710#i64,
      1408399650#i64, 1820000#i64, 122439#i64, 1460038#i64, 4#i64, 2048#i64,
      1598398870#i64, 24974992#i64, 25636#i64, 413#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      3#i64, 4#i64, 311#i64, 112#i64, 15#i64, 82168445#i64, 20012#i64,
      7319170673#i64, 11050000#i64, 137672#i64, 1585447#i64, 6#i64, 2048#i64,
      1762729829#i64, 27542663#i64, 26556#i64, 428#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      3#i64, 5#i64, 295#i64, 112#i64, 20#i64, 81845302#i64, 20280#i64,
      78242118235#i64, 139400000#i64, 155805#i64, 1586811#i64, 8#i64, 2048#i64,
      1968199337#i64, 30753124#i64, 27839#i64, 448#i64, 7#i64, 9#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      4#i64, 4#i64, 261#i64, 112#i64, 17#i64, 71668357#i64, 20336#i64,
      1343925031#i64, 1820000#i64, 56615#i64, 1485833#i64, 4#i64, 2048#i64,
      567681091#i64, 15768929#i64, 19884#i64, 548#i64, 5#i64, 5#i64, 5#i64,
      5#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      4#i64, 5#i64, 295#i64, 112#i64, 28#i64, 79631170#i64, 20813#i64,
      7850282818#i64, 12840000#i64, 69487#i64, 1591739#i64, 6#i64, 2048#i64,
      910538360#i64, 14227172#i64, 28312#i64, 455#i64, 5#i64, 5#i64, 5#i64,
      5#i64, 0#i64, 0#i64
      ]
    ]

/-- [rime::params::STAMPED_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.STAMPED_87 : Array (Array Std.I64 23#usize) 9#usize :=
  Array.make 9#usize [
    Array.make 23#usize [
      2#i64, 2#i64, 261#i64, 112#i64, 8#i64, 93600000#i64, 19070#i64,
      1570000000#i64, 1820000#i64, 83600#i64, 1583000#i64, 4#i64, 2800#i64,
      2660000000#i64, 49500000#i64, 55500#i64, 1020#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 3#i64, 261#i64, 112#i64, 9#i64, 93200000#i64, 19180#i64,
      7114000000#i64, 9097000#i64, 87500#i64, 1641000#i64, 6#i64, 2800#i64,
      2750000000#i64, 51400000#i64, 56000#i64, 1040#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 4#i64, 277#i64, 112#i64, 9#i64, 102000000#i64, 18960#i64,
      8019000000#i64, 10950000#i64, 87300#i64, 1655000#i64, 6#i64, 2800#i64,
      2510000000#i64, 43400000#i64, 51000#i64, 871#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      2#i64, 5#i64, 295#i64, 112#i64, 10#i64, 101000000#i64, 19180#i64,
      8702000000#i64, 12840000#i64, 91100#i64, 1656000#i64, 6#i64, 2800#i64,
      2620000000#i64, 47000000#i64, 52200#i64, 923#i64, 7#i64, 7#i64, 9#i64,
      0#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      3#i64, 3#i64, 261#i64, 112#i64, 13#i64, 73800000#i64, 18870#i64,
      1389000000#i64, 1820000#i64, 46600#i64, 1583000#i64, 4#i64, 2800#i64,
      1600000000#i64, 23500000#i64, 59700#i64, 882#i64, 5#i64, 5#i64, 5#i64,
      5#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      3#i64, 4#i64, 311#i64, 112#i64, 17#i64, 77300000#i64, 19190#i64,
      7094000000#i64, 11050000#i64, 51600#i64, 1645000#i64, 6#i64, 2800#i64,
      1630000000#i64, 24300000#i64, 57500#i64, 863#i64, 5#i64, 5#i64, 5#i64,
      5#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      3#i64, 5#i64, 295#i64, 112#i64, 22#i64, 79700000#i64, 19530#i64,
      77440000000#i64, 139400000#i64, 57700#i64, 1666000#i64, 8#i64, 2800#i64,
      1680000000#i64, 26100000#i64, 55900#i64, 876#i64, 5#i64, 5#i64, 5#i64,
      5#i64, 0#i64, 0#i64
      ],
    Array.make 23#usize [
      4#i64, 4#i64, 261#i64, 112#i64, 25#i64, 60100000#i64, 20120#i64,
      1253000000#i64, 1820000#i64, 49100#i64, 1583000#i64, 4#i64, 2800#i64,
      1350000000#i64, 22700000#i64, 56400#i64, 953#i64, 3#i64, 3#i64, 3#i64,
      5#i64, 5#i64, 0#i64
      ],
    Array.make 23#usize [
      4#i64, 5#i64, 295#i64, 112#i64, 33#i64, 73400000#i64, 19780#i64,
      7526000000#i64, 12840000#i64, 28500#i64, 1662000#i64, 6#i64, 2800#i64,
      924000000#i64, 11700000#i64, 62400#i64, 787#i64, 3#i64, 3#i64, 3#i64,
      3#i64, 3#i64, 3#i64
      ]
    ]

/-- [rime::params::ESTIMATES_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.ESTIMATES_87 : Array (Array Std.I64 19#usize) 7#usize :=
  Array.make 7#usize [
    Array.make 19#usize [
      4#i64, 7#i64, 860#i64, 350#i64, 8#i64, 99000000#i64, 20450#i64,
      267300000000#i64, 454000000#i64, 26#i64, (-31970000000)#i64, 9#i64,
      9#i64, 62#i64, 160000#i64, 49000#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      5#i64, 7#i64, 760#i64, 465#i64, 12#i64, 84000000#i64, 21160#i64,
      62550000000#i64, 116000000#i64, 26#i64, (-31740000000)#i64, 8#i64, 5#i64,
      28#i64, 137000#i64, 57000#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      5#i64, 8#i64, 860#i64, 350#i64, 12#i64, 84000000#i64, 21160#i64,
      254400000000#i64, 473000000#i64, 26#i64, (-32180000000)#i64, 9#i64,
      9#i64, 62#i64, 160000#i64, 53000#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      6#i64, 8#i64, 760#i64, 465#i64, 20#i64, 73000000#i64, 21710#i64,
      60880000000#i64, 123000000#i64, 26#i64, (-31970000000)#i64, 8#i64, 5#i64,
      28#i64, 136000#i64, 59000#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      5#i64, 9#i64, 730#i64, 327#i64, 12#i64, 85000000#i64, 21280#i64,
      6736000000000#i64, 13000000000#i64, 26#i64, (-32430000000)#i64, 11#i64,
      16#i64, 107#i64, 559000#i64, 123000#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      6#i64, 9#i64, 860#i64, 350#i64, 20#i64, 73000000#i64, 21710#i64,
      246000000000#i64, 495000000#i64, 26#i64, (-32420000000)#i64, 9#i64,
      9#i64, 62#i64, 158000#i64, 55000#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      7#i64, 10#i64, 860#i64, 350#i64, 40#i64, 68000000#i64, 22700#i64,
      247000000000#i64, 520000000#i64, 26#i64, (-32670000000)#i64, 9#i64,
      9#i64, 62#i64, 157000#i64, 58000#i64, 0#i64, 0#i64, 0#i64
      ]
    ]

/-- [rime::params::ESTIMATES_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.ESTIMATES_65 : Array (Array Std.I64 19#usize) 7#usize :=
  Array.make 7#usize [
    Array.make 19#usize [
      3#i64, 5#i64, 47899#i64, 1990#i64, 10#i64, 150200000#i64, 21618#i64,
      172340000000#i64, 456400000#i64, 34#i64, (-41025384416)#i64, 9#i64,
      213#i64, 144#i64, 133067#i64, 50051#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      4#i64, 5#i64, 25508#i64, 1075#i64, 20#i64, 121200000#i64, 22520#i64,
      16848000000#i64, 47900000#i64, 34#i64, (-40745720020)#i64, 7#i64, 0#i64,
      0#i64, 0#i64, 0#i64, 213#i64, 143#i64, 53469#i64
      ],
    Array.make 19#usize [
      4#i64, 7#i64, 44065#i64, 1852#i64, 25#i64, 123700000#i64, 22741#i64,
      679210000000#i64, 2078000000#i64, 32#i64, (-38770903018)#i64, 10#i64,
      440#i64, 296#i64, 163119#i64, 48241#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      5#i64, 7#i64, 48629#i64, 2033#i64, 66#i64, 104700000#i64, 23482#i64,
      157310000000#i64, 504200000#i64, 32#i64, (-38805325196)#i64, 9#i64,
      329#i64, 222#i64, 91275#i64, 22856#i64, 593#i64, 399#i64, 76219#i64
      ],
    Array.make 19#usize [
      5#i64, 9#i64, 38449#i64, 1617#i64, 90#i64, 106800000#i64, 23705#i64,
      17469000000000#i64, 59520000000#i64, 30#i64, (-36780326544)#i64, 12#i64,
      782#i64, 526#i64, 559622#i64, 122797#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      6#i64, 9#i64, 43013#i64, 1796#i64, 274#i64, 93100000#i64, 24334#i64,
      652380000000#i64, 2312000000#i64, 30#i64, (-36579223665)#i64, 10#i64,
      461#i64, 306#i64, 158927#i64, 55407#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 19#usize [
      7#i64, 10#i64, 40010#i64, 1685#i64, 480#i64, 83200000#i64, 24931#i64,
      624740000000#i64, 2350000000#i64, 30#i64, (-36937000000)#i64, 10#i64,
      592#i64, 398#i64, 126882#i64, 31682#i64, 1372#i64, 923#i64, 82055#i64
      ]
    ]

/-- [rime::params::MASKED_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.MASKED_87 : Array (Array Std.I64 12#usize) 28#usize :=
  Array.make 28#usize [
    Array.make 12#usize [
      2#i64, 2#i64, 261#i64, 112#i64, 5#i64, 174100000#i64, 18957#i64,
      1805000000#i64, 1820000#i64, 36#i64, (-40703248438)#i64, 4#i64
      ],
    Array.make 12#usize [
      2#i64, 3#i64, 261#i64, 112#i64, 5#i64, 177000000#i64, 19110#i64,
      8408000000#i64, 9097000#i64, 32#i64, (-38780684370)#i64, 6#i64
      ],
    Array.make 12#usize [
      2#i64, 4#i64, 277#i64, 112#i64, 6#i64, 179000000#i64, 19214#i64,
      9317000000#i64, 10960000#i64, 30#i64, (-36177957332)#i64, 6#i64
      ],
    Array.make 12#usize [
      2#i64, 5#i64, 295#i64, 112#i64, 6#i64, 180600000#i64, 19297#i64,
      10140000000#i64, 12840000#i64, 30#i64, (-36128587665)#i64, 6#i64
      ],
    Array.make 12#usize [
      2#i64, 6#i64, 311#i64, 112#i64, 6#i64, 182500000#i64, 19395#i64,
      10920000000#i64, 14730000#i64, 30#i64, (-36095951469)#i64, 6#i64
      ],
    Array.make 12#usize [
      2#i64, 7#i64, 325#i64, 112#i64, 7#i64, 184000000#i64, 19473#i64,
      11700000000#i64, 16620000#i64, 30#i64, (-36208172080)#i64, 6#i64
      ],
    Array.make 12#usize [
      2#i64, 8#i64, 277#i64, 112#i64, 7#i64, 185300000#i64, 19539#i64,
      12440000000#i64, 18270000#i64, 30#i64, (-36469300447)#i64, 6#i64
      ],
    Array.make 12#usize [
      3#i64, 3#i64, 261#i64, 112#i64, 8#i64, 123900000#i64, 19710#i64,
      1545000000#i64, 1820000#i64, 36#i64, (-40782443536)#i64, 4#i64
      ],
    Array.make 12#usize [
      3#i64, 4#i64, 311#i64, 112#i64, 9#i64, 127900000#i64, 20012#i64,
      7996000000#i64, 11050000#i64, 32#i64, (-38747357024)#i64, 6#i64
      ],
    Array.make 12#usize [
      3#i64, 5#i64, 295#i64, 112#i64, 11#i64, 131500000#i64, 20280#i64,
      87530000000#i64, 139400000#i64, 30#i64, (-36355353544)#i64, 8#i64
      ],
    Array.make 12#usize [
      3#i64, 6#i64, 331#i64, 112#i64, 14#i64, 134300000#i64, 20486#i64,
      103600000000#i64, 188600000#i64, 30#i64, (-36526852306)#i64, 8#i64
      ],
    Array.make 12#usize [
      3#i64, 7#i64, 365#i64, 112#i64, 16#i64, 136900000#i64, 20676#i64,
      119700000000#i64, 246000000#i64, 30#i64, (-36447517579)#i64, 8#i64
      ],
    Array.make 12#usize [
      3#i64, 8#i64, 397#i64, 112#i64, 19#i64, 139400000#i64, 20856#i64,
      136500000000#i64, 311600000#i64, 30#i64, (-36565108714)#i64, 8#i64
      ],
    Array.make 12#usize [
      4#i64, 4#i64, 261#i64, 112#i64, 12#i64, 97800000#i64, 20336#i64,
      1385000000#i64, 1820000#i64, 36#i64, (-40808813999)#i64, 4#i64
      ],
    Array.make 12#usize [
      4#i64, 5#i64, 295#i64, 112#i64, 17#i64, 102700000#i64, 20813#i64,
      7873000000#i64, 12840000#i64, 30#i64, (-36272622955)#i64, 6#i64
      ],
    Array.make 12#usize [
      4#i64, 6#i64, 360#i64, 112#i64, 26#i64, 106600000#i64, 21184#i64,
      93470000000#i64, 189900000#i64, 30#i64, (-36494399004)#i64, 8#i64
      ],
    Array.make 12#usize [
      4#i64, 7#i64, 423#i64, 112#i64, 38#i64, 110500000#i64, 21549#i64,
      476100000000#i64, 1173000000#i64, 30#i64, (-36509402555)#i64, 9#i64
      ],
    Array.make 12#usize [
      4#i64, 8#i64, 484#i64, 112#i64, 59#i64, 114000000#i64, 21872#i64,
      590300000000#i64, 1722000000#i64, 30#i64, (-36578015541)#i64, 9#i64
      ],
    Array.make 12#usize [
      5#i64, 5#i64, 261#i64, 112#i64, 18#i64, 81600000#i64, 20880#i64,
      1274000000#i64, 1820000#i64, 36#i64, (-40824539514)#i64, 4#i64
      ],
    Array.make 12#usize [
      5#i64, 6#i64, 331#i64, 112#i64, 34#i64, 86800000#i64, 21493#i64,
      7880000000#i64, 14800000#i64, 30#i64, (-36490530516)#i64, 6#i64
      ],
    Array.make 12#usize [
      5#i64, 7#i64, 423#i64, 112#i64, 69#i64, 91600000#i64, 22045#i64,
      100600000000#i64, 249200000#i64, 32#i64, (-39096465073)#i64, 8#i64
      ],
    Array.make 12#usize [
      5#i64, 8#i64, 517#i64, 112#i64, 157#i64, 95900000#i64, 22527#i64,
      552000000000#i64, 1735000000#i64, 30#i64, (-36730946847)#i64, 9#i64
      ],
    Array.make 12#usize [
      6#i64, 6#i64, 272#i64, 112#i64, 28#i64, 70500000#i64, 21367#i64,
      1194000000#i64, 1825000#i64, 36#i64, (-40791763743)#i64, 4#i64
      ],
    Array.make 12#usize [
      6#i64, 7#i64, 365#i64, 112#i64, 74#i64, 76100000#i64, 22139#i64,
      7922000000#i64, 16770000#i64, 32#i64, (-38969560528)#i64, 6#i64
      ],
    Array.make 12#usize [
      6#i64, 8#i64, 484#i64, 112#i64, 240#i64, 81300000#i64, 22833#i64,
      109200000000#i64, 317600000#i64, 32#i64, (-39318032121)#i64, 8#i64
      ],
    Array.make 12#usize [
      7#i64, 7#i64, 284#i64, 112#i64, 44#i64, 62400000#i64, 21816#i64,
      1133000000#i64, 1830000#i64, 36#i64, (-40793714062)#i64, 4#i64
      ],
    Array.make 12#usize [
      7#i64, 8#i64, 397#i64, 112#i64, 180#i64, 68300000#i64, 22743#i64,
      8068000000#i64, 18770000#i64, 30#i64, (-36491189131)#i64, 6#i64
      ],
    Array.make 12#usize [
      8#i64, 8#i64, 295#i64, 112#i64, 72#i64, 56200000#i64, 22234#i64,
      1084000000#i64, 1834000#i64, 36#i64, (-40780604840)#i64, 4#i64
      ]
    ]

/-- [rime::params::MASKED_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.MASKED_65 : Array (Array Std.I64 12#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 12#usize [
      2#i64, 2#i64, 14689#i64, 557#i64, 9#i64, 210000000#i64, 20765#i64,
      4565000000#i64, 8840000#i64, 36#i64, (-40888982674)#i64, 6#i64
      ],
    Array.make 12#usize [
      2#i64, 3#i64, 13998#i64, 552#i64, 10#i64, 213400000#i64, 20928#i64,
      20830000000#i64, 43120000#i64, 34#i64, (-40361934214)#i64, 7#i64
      ],
    Array.make 12#usize [
      2#i64, 4#i64, 13852#i64, 552#i64, 11#i64, 216100000#i64, 21057#i64,
      23010000000#i64, 51530000#i64, 34#i64, (-40579990539)#i64, 7#i64
      ],
    Array.make 12#usize [
      2#i64, 5#i64, 13994#i64, 571#i64, 12#i64, 218400000#i64, 21166#i64,
      25370000000#i64, 61610000#i64, 34#i64, (-40688733096)#i64, 7#i64
      ],
    Array.make 12#usize [
      3#i64, 3#i64, 14270#i64, 557#i64, 17#i64, 151400000#i64, 21702#i64,
      3894000000#i64, 8737000#i64, 36#i64, (-40901049006)#i64, 6#i64
      ],
    Array.make 12#usize [
      3#i64, 4#i64, 14109#i64, 588#i64, 25#i64, 156700000#i64, 22065#i64,
      20290000000#i64, 53940000#i64, 34#i64, (-40536916440)#i64, 7#i64
      ],
    Array.make 12#usize [
      3#i64, 5#i64, 16377#i64, 599#i64, 37#i64, 161800000#i64, 22409#i64,
      230200000000#i64, 733300000#i64, 34#i64, (-40936507709)#i64, 9#i64
      ],
    Array.make 12#usize [
      4#i64, 4#i64, 14052#i64, 557#i64, 36#i64, 120600000#i64, 22467#i64,
      3502000000#i64, 8683000#i64, 36#i64, (-40897845931)#i64, 6#i64
      ],
    Array.make 12#usize [
      4#i64, 5#i64, 16377#i64, 599#i64, 83#i64, 127300000#i64, 23056#i64,
      20820000000#i64, 67540000#i64, 34#i64, (-40642490976)#i64, 7#i64
      ],
    Array.make 12#usize [
      5#i64, 5#i64, 14306#i64, 581#i64, 81#i64, 101200000#i64, 23108#i64,
      3289000000#i64, 8972000#i64, 36#i64, (-40619952429)#i64, 6#i64
      ]
    ]

/-- [rime::params::STOCK_87]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.STOCK_87 : Array (Array Std.I64 13#usize) 27#usize :=
  Array.make 27#usize [
    Array.make 13#usize [
      2#i64, 5#i64, 0#i64, 0#i64, 12#i64, 204500000#i64, 20498#i64,
      23620000000#i64, 59390000#i64, 32#i64, (-36509369500)#i64, 6#i64, 5#i64
      ],
    Array.make 13#usize [
      3#i64, 5#i64, 0#i64, 0#i64, 35#i64, 146700000#i64, 21374#i64,
      201900000000#i64, 644800000#i64, 32#i64, (-36939939972)#i64, 8#i64,
      14#i64
      ],
    Array.make 13#usize [
      4#i64, 5#i64, 0#i64, 0#i64, 76#i64, 116700000#i64, 22117#i64,
      18350000000#i64, 59390000#i64, 32#i64, (-36626407359)#i64, 6#i64, 28#i64
      ],
    Array.make 13#usize [
      5#i64, 5#i64, 0#i64, 0#i64, 86#i64, 93400000#i64, 22247#i64,
      3061000000#i64, 8484000#i64, 32#i64, (-35337917170)#i64, 4#i64, 32#i64
      ],
    Array.make 13#usize [
      2#i64, 4#i64, 0#i64, 0#i64, 11#i64, 201900000#i64, 20371#i64,
      21630000000#i64, 50900000#i64, 32#i64, (-36238786560)#i64, 6#i64, 5#i64
      ],
    Array.make 13#usize [
      3#i64, 4#i64, 0#i64, 0#i64, 25#i64, 144900000#i64, 21247#i64,
      18540000000#i64, 50900000#i64, 32#i64, (-36213016757)#i64, 6#i64, 10#i64
      ],
    Array.make 13#usize [
      4#i64, 4#i64, 0#i64, 0#i64, 38#i64, 111300000#i64, 21623#i64,
      3301000000#i64, 8484000#i64, 32#i64, (-35304631174)#i64, 4#i64, 15#i64
      ],
    Array.make 13#usize [
      2#i64, 3#i64, 0#i64, 0#i64, 10#i64, 199400000#i64, 20248#i64,
      19470000000#i64, 42420000#i64, 32#i64, (-35750234031)#i64, 5#i64, 5#i64
      ],
    Array.make 13#usize [
      3#i64, 3#i64, 0#i64, 0#i64, 18#i64, 139600000#i64, 20870#i64,
      3651000000#i64, 8484000#i64, 32#i64, (-35197256991)#i64, 4#i64, 7#i64
      ],
    Array.make 13#usize [
      2#i64, 2#i64, 0#i64, 0#i64, 9#i64, 194400000#i64, 19999#i64,
      4255000000#i64, 8484000#i64, 32#i64, (-35083440358)#i64, 4#i64, 4#i64
      ],
    Array.make 13#usize [
      2#i64, 6#i64, 0#i64, 0#i64, 0#i64, 204500000#i64, 20498#i64,
      25090000000#i64, 67870000#i64, 32#i64, (-36703716770)#i64, 6#i64, 6#i64
      ],
    Array.make 13#usize [
      2#i64, 8#i64, 0#i64, 0#i64, 0#i64, 207100000#i64, 20624#i64,
      28340000000#i64, 84840000#i64, 30#i64, (-34354369659)#i64, 7#i64, 6#i64
      ],
    Array.make 13#usize [
      2#i64, 10#i64, 0#i64, 0#i64, 0#i64, 209600000#i64, 20745#i64,
      31300000000#i64, 101800000#i64, 32#i64, (-36980742161)#i64, 7#i64, 7#i64
      ],
    Array.make 13#usize [
      3#i64, 6#i64, 0#i64, 0#i64, 0#i64, 150200000#i64, 21618#i64,
      235500000000#i64, 865300000#i64, 30#i64, (-34570191766)#i64, 8#i64,
      18#i64
      ],
    Array.make 13#usize [
      3#i64, 7#i64, 0#i64, 0#i64, 0#i64, 155700000#i64, 21997#i64,
      275000000000#i64, 1120000000#i64, 30#i64, (-34857954575)#i64, 9#i64,
      24#i64
      ],
    Array.make 13#usize [
      3#i64, 8#i64, 0#i64, 0#i64, 0#i64, 157500000#i64, 22119#i64,
      313200000000#i64, 1409000000#i64, 28#i64, (-32428076827)#i64, 9#i64,
      32#i64
      ],
    Array.make 13#usize [
      3#i64, 10#i64, 0#i64, 0#i64, 0#i64, 161200000#i64, 22369#i64,
      387300000000#i64, 2087000000#i64, 30#i64, (-34892314313)#i64, 10#i64,
      57#i64
      ],
    Array.make 13#usize [
      4#i64, 6#i64, 0#i64, 0#i64, 0#i64, 120900000#i64, 22493#i64,
      214600000000#i64, 865300000#i64, 32#i64, (-37204080460)#i64, 8#i64,
      56#i64
      ],
    Array.make 13#usize [
      4#i64, 7#i64, 0#i64, 0#i64, 0#i64, 123700000#i64, 22741#i64,
      1088000000000#i64, 5269000000#i64, 30#i64, (-34801046258)#i64, 10#i64,
      120#i64
      ],
    Array.make 13#usize [
      4#i64, 8#i64, 0#i64, 0#i64, 0#i64, 129500000#i64, 23245#i64,
      1359000000000#i64, 7635000000#i64, 30#i64, (-35042638169)#i64, 11#i64,
      277#i64
      ],
    Array.make 13#usize [
      4#i64, 9#i64, 0#i64, 0#i64, 0#i64, 133900000#i64, 23621#i64,
      1652000000000#i64, 10640000000#i64, 30#i64, (-35084514100)#i64, 11#i64,
      672#i64
      ],
    Array.make 13#usize [
      5#i64, 6#i64, 0#i64, 0#i64, 0#i64, 99000000#i64, 22868#i64,
      18200000000#i64, 67870000#i64, 32#i64, (-36892695331)#i64, 6#i64, 98#i64
      ],
    Array.make 13#usize [
      5#i64, 7#i64, 0#i64, 0#i64, 0#i64, 103600000#i64, 23365#i64,
      233500000000#i64, 1120000000#i64, 30#i64, (-34933116503)#i64, 9#i64,
      395#i64
      ],
    Array.make 13#usize [
      6#i64, 6#i64, 0#i64, 0#i64, 0#i64, 80600000#i64, 22741#i64,
      2840000000#i64, 8484000#i64, 32#i64, (-35372276909)#i64, 4#i64, 71#i64
      ],
    Array.make 13#usize [
      6#i64, 7#i64, 0#i64, 0#i64, 0#i64, 86400000#i64, 23493#i64,
      18460000000#i64, 76350000#i64, 32#i64, (-37135360984)#i64, 6#i64, 453#i64
      ],
    Array.make 13#usize [
      7#i64, 7#i64, 0#i64, 0#i64, 0#i64, 71600000#i64, 23245#i64,
      2713000000#i64, 8484000#i64, 32#i64, (-35420595291)#i64, 4#i64, 180#i64
      ],
    Array.make 13#usize [
      8#i64, 8#i64, 0#i64, 0#i64, 0#i64, 64100000#i64, 23612#i64,
      2602000000#i64, 8484000#i64, 32#i64, (-35440996385)#i64, 4#i64, 489#i64
      ]
    ]

/-- [rime::params::STOCK_65]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.STOCK_65 : Array (Array Std.I64 13#usize) 19#usize :=
  Array.make 19#usize [
    Array.make 13#usize [
      2#i64, 5#i64, 0#i64, 0#i64, 18#i64, 230900000#i64, 21748#i64,
      36810000000#i64, 138400000#i64, 32#i64, (-32667521254)#i64, 7#i64, 8#i64
      ],
    Array.make 13#usize [
      3#i64, 5#i64, 0#i64, 0#i64, 75#i64, 170700000#i64, 22997#i64,
      321900000000#i64, 1503000000#i64, 30#i64, (-30623116821)#i64, 9#i64,
      28#i64
      ],
    Array.make 13#usize [
      4#i64, 5#i64, 0#i64, 0#i64, 213#i64, 133900000#i64, 23621#i64,
      29160000000#i64, 144200000#i64, 32#i64, (-31197568697)#i64, 7#i64, 78#i64
      ],
    Array.make 13#usize [
      5#i64, 5#i64, 0#i64, 0#i64, 244#i64, 107200000#i64, 23747#i64,
      4839000000#i64, 19770000#i64, 34#i64, (-33711198307)#i64, 5#i64, 89#i64
      ],
    Array.make 13#usize [
      2#i64, 4#i64, 0#i64, 0#i64, 17#i64, 228200000#i64, 21623#i64,
      33810000000#i64, 118700000#i64, 32#i64, (-32546188428)#i64, 7#i64, 7#i64
      ],
    Array.make 13#usize [
      3#i64, 4#i64, 0#i64, 0#i64, 48#i64, 166900000#i64, 22748#i64,
      29300000000#i64, 118700000#i64, 32#i64, (-32387274638)#i64, 7#i64, 18#i64
      ],
    Array.make 13#usize [
      4#i64, 4#i64, 0#i64, 0#i64, 83#i64, 128000000#i64, 23116#i64,
      5206000000#i64, 19770000#i64, 34#i64, (-33694018438)#i64, 5#i64, 31#i64
      ],
    Array.make 13#usize [
      2#i64, 3#i64, 0#i64, 0#i64, 14#i64, 225500000#i64, 21498#i64,
      30320000000#i64, 98850000#i64, 32#i64, (-31857919919)#i64, 6#i64, 6#i64
      ],
    Array.make 13#usize [
      3#i64, 3#i64, 0#i64, 0#i64, 31#i64, 161200000#i64, 22369#i64,
      5749000000#i64, 18950000#i64, 32#i64, (-32810328916)#i64, 5#i64, 12#i64
      ],
    Array.make 13#usize [
      2#i64, 2#i64, 0#i64, 0#i64, 12#i64, 222800000#i64, 21372#i64,
      6652000000#i64, 18950000#i64, 32#i64, (-32711544669)#i64, 5#i64, 5#i64
      ],
    Array.make 13#usize [
      2#i64, 6#i64, 0#i64, 0#i64, 0#i64, 233600000#i64, 21872#i64,
      39350000000#i64, 164800000#i64, 32#i64, (-31454192993)#i64, 7#i64, 8#i64
      ],
    Array.make 13#usize [
      2#i64, 8#i64, 0#i64, 0#i64, 0#i64, 236400000#i64, 21999#i64,
      44540000000#i64, 206000000#i64, 32#i64, (-31663572648)#i64, 8#i64, 10#i64
      ],
    Array.make 13#usize [
      3#i64, 6#i64, 0#i64, 0#i64, 0#i64, 174500000#i64, 23243#i64,
      377200000000#i64, 2101000000#i64, 30#i64, (-29621315699)#i64, 9#i64,
      41#i64
      ],
    Array.make 13#usize [
      3#i64, 7#i64, 0#i64, 0#i64, 0#i64, 178400000#i64, 23494#i64,
      439600000000#i64, 2719000000#i64, 30#i64, (-30119531906)#i64, 10#i64,
      63#i64
      ],
    Array.make 13#usize [
      3#i64, 8#i64, 0#i64, 0#i64, 0#i64, 182400000#i64, 23748#i64,
      503400000000#i64, 3419000000#i64, 28#i64, (-27693949125)#i64, 10#i64,
      97#i64
      ],
    Array.make 13#usize [
      4#i64, 6#i64, 0#i64, 0#i64, 0#i64, 139900000#i64, 24124#i64,
      346000000000#i64, 2101000000#i64, 30#i64, (-29630979376)#i64, 9#i64,
      206#i64
      ],
    Array.make 13#usize [
      4#i64, 7#i64, 0#i64, 0#i64, 0#i64, 144400000#i64, 24494#i64,
      1773000000000#i64, 12790000000#i64, 30#i64, (-30091614618)#i64, 11#i64,
      628#i64
      ],
    Array.make 13#usize [
      5#i64, 6#i64, 0#i64, 0#i64, 0#i64, 114400000#i64, 24494#i64,
      29290000000#i64, 158200000#i64, 30#i64, (-30614526886)#i64, 7#i64,
      447#i64
      ],
    Array.make 13#usize [
      6#i64, 6#i64, 0#i64, 0#i64, 0#i64, 93400000#i64, 24371#i64,
      4539000000#i64, 19770000#i64, 34#i64, (-33851858486)#i64, 5#i64, 276#i64
      ]
    ]

/-- [rime::params::{rime::params::Row}::find]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.find
  (suite : params.Suite) (t : Std.U16) (n : Std.U16) :
  Result (Option params.Row)
  := do
  match suite with
  | params.Suite.Masked65 =>
    if n <= 5#u16
    then
      let s ← lift (Array.to_slice params.STOCK_65)
      let o ← params.find s t n
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.index_usize params.STOCK_65 val
        let s1 ← lift (Array.to_slice a)
        let r ← params.basic params.Suite.Masked65 s1
        ok (some r)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          params.Row residual
    else ok none
  | params.Suite.Flags65 =>
    let s ← lift (Array.to_slice params.STOCK_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.STOCK_65 val
      let r ← params.flags_first params.Suite.Flags65 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Masked87 =>
    if n <= 5#u16
    then
      let s ← lift (Array.to_slice params.STOCK_87)
      let o ← params.find s t n
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.index_usize params.STOCK_87 val
        let s1 ← lift (Array.to_slice a)
        let r ← params.basic params.Suite.Masked87 s1
        ok (some r)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          params.Row residual
    else ok none
  | params.Suite.Flags87 =>
    let s ← lift (Array.to_slice params.STOCK_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.STOCK_87 val
      let r ← params.flags_first params.Suite.Flags87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Gaussian65 =>
    let s ← lift (Array.to_slice params.MASKED_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.MASKED_65 val
      let s1 ← lift (Array.to_slice a)
      let r ← params.basic params.Suite.Gaussian65 s1
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Gaussian87 =>
    let s ← lift (Array.to_slice params.MASKED_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.MASKED_87 val
      let s1 ← lift (Array.to_slice a)
      let r ← params.basic params.Suite.Gaussian87 s1
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Estimates65 =>
    let s ← lift (Array.to_slice params.ESTIMATES_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.ESTIMATES_65 val
      let r ← params.with_estimates params.Suite.Estimates65 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Estimates87 =>
    let s ← lift (Array.to_slice params.ESTIMATES_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.ESTIMATES_87 val
      let r ← params.with_estimates params.Suite.Estimates87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Open65 =>
    let s ← lift (Array.to_slice params.OPEN_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.OPEN_65 val
      let r ← params.open a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Stamped87 =>
    let s ← lift (Array.to_slice params.STAMPED_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.STAMPED_87 val
      let r ← params.with_columns params.Suite.Stamped87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Seeded65 =>
    if n > t
    then
      let s ← lift (Array.to_slice params.STOCK_65)
      let o ← params.find s t n
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.index_usize params.STOCK_65 val
        let r ← params.flags_first params.Suite.Seeded65 a
        ok (some r)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          params.Row residual
    else ok none
  | params.Suite.Seeded87 =>
    if n > t
    then
      let s ← lift (Array.to_slice params.STOCK_87)
      let o ← params.find s t n
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.index_usize params.STOCK_87 val
        let r ← params.flags_first params.Suite.Seeded87 a
        ok (some r)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          params.Row residual
    else ok none
  | params.Suite.Plain87 =>
    let s ← lift (Array.to_slice params.PLAIN_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.PLAIN_87 val
      let r ← params.with_columns params.Suite.Plain87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Clear65 =>
    let s ← lift (Array.to_slice params.CLEAR_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.CLEAR_65 val
      let r ← params.clear params.Suite.Clear65 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Clear87 =>
    let s ← lift (Array.to_slice params.CLEAR_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.CLEAR_87 val
      let r ← params.clear params.Suite.Clear87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Shaped65 =>
    let s ← lift (Array.to_slice params.SHAPED_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.SHAPED_65 val
      let r ← params.shaped params.Suite.Shaped65 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.Shaped87 =>
    let s ← lift (Array.to_slice params.SHAPED_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.SHAPED_87 val
      let r ← params.shaped params.Suite.Shaped87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.ShapedFlags65 =>
    let s ← lift (Array.to_slice params.SHAPED_65)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.SHAPED_65 val
      let r ← params.shaped params.Suite.ShapedFlags65 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | params.Suite.ShapedFlags87 =>
    let s ← lift (Array.to_slice params.SHAPED_87)
    let o ← params.find s t n
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize params.SHAPED_87 val
      let r ← params.shaped params.Suite.ShapedFlags87 a
      ok (some r)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual

/-- [rime::params::SUITES]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.SUITES : Array params.Suite 13#usize :=
  Array.make 13#usize [
    params.Suite.Masked65, params.Suite.Flags65, params.Suite.Masked87,
    params.Suite.Flags87, params.Suite.Gaussian65, params.Suite.Gaussian87,
    params.Suite.Estimates65, params.Suite.Estimates87, params.Suite.Open65,
    params.Suite.Stamped87, params.Suite.Seeded65, params.Suite.Seeded87,
    params.Suite.Plain87
    ]

/-- [rime::params::LATER]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.LATER : Array params.Suite 6#usize :=
  Array.make 6#usize [
    params.Suite.Clear65, params.Suite.Shaped65, params.Suite.Clear87,
    params.Suite.Shaped87, params.Suite.ShapedFlags65,
    params.Suite.ShapedFlags87
    ]

/-- [rime::params::{rime::params::Suite}::of]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.of (byte : Std.U8) : Result (Option params.Suite) := do
  if byte >= 14#u8
  then
    let i ← lift (core.convert.num.FromUsizeU8.from byte)
    let s ← lift (Array.to_slice params.LATER)
    let i1 := Slice.len s
    let i2 ← 14#usize + i1
    if i < i2
    then
      let i3 ← lift (core.convert.num.FromUsizeU8.from byte)
      let i4 ← i3 - 14#usize
      let s1 ← Array.index_usize params.LATER i4
      ok (some s1)
    else
      if byte >= 1#u8
      then
        let i3 ← lift (core.convert.num.FromUsizeU8.from byte)
        let s1 ← lift (Array.to_slice params.SUITES)
        let i4 := Slice.len s1
        if i3 <= i4
        then
          let i5 ← lift (core.convert.num.FromUsizeU8.from byte)
          let i6 ← i5 - 1#usize
          let s2 ← Array.index_usize params.SUITES i6
          ok (some s2)
        else ok none
      else ok none
  else
    if byte >= 1#u8
    then
      let i ← lift (core.convert.num.FromUsizeU8.from byte)
      let s ← lift (Array.to_slice params.SUITES)
      let i1 := Slice.len s
      if i <= i1
      then
        let i2 ← lift (core.convert.num.FromUsizeU8.from byte)
        let i3 ← i2 - 1#usize
        let s1 ← Array.index_usize params.SUITES i3
        ok (some s1)
      else ok none
    else ok none

/-- [rime::params::{rime::params::Suite}::{impl core::ops::function::FnOnce<(rime::params::Suite,), bool> for rime::params::{rime::params::Suite}::shaped}::call_once]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.P.Insts.CoreOpsFunctionFnOnceTupleSuiteBool.call_once
  (state : params.Suite → Result Bool) (args : params.Suite) :
  Result Bool
  := do
  params.Suite.shaped args

/-- Trait implementation: [rime::params::{rime::params::Suite}::{impl core::ops::function::FnOnce<(rime::params::Suite,), bool> for rime::params::{rime::params::Suite}::shaped}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.P.Insts.CoreOpsFunctionFnOnceTupleSuiteBool : core.ops.function.FnOnce
  (params.Suite → Result Bool) params.Suite Bool := {
  call_once := P.Insts.CoreOpsFunctionFnOnceTupleSuiteBool.call_once
}

/-- [rime::params::{impl core::cmp::PartialEq<rime::params::Suite> for rime::params::Suite}::eq]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.Insts.CoreCmpPartialEqSuite.eq
  (self : params.Suite) (other : params.Suite) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [rime::params::{rime::params::Suite}::byte]: loop body 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.Suite.byte_loop0.body
  (self : params.Suite) (iter : core.ops.range.Range Std.Usize) (byte : Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done byte)
  | some a =>
    let s ← Array.index_usize params.LATER a
    let b ← params.Suite.Insts.CoreCmpPartialEqSuite.eq s self
    if b
    then
      let i ← lift (UScalar.cast .U8 a)
      let byte1 ← 14#u8 + i
      ok (cont (iter1, byte1))
    else ok (cont (iter1, byte))

/-- [rime::params::{rime::params::Suite}::byte]: loop 0:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.Suite.byte_loop0
  (iter : core.ops.range.Range Std.Usize) (self : params.Suite) (byte : Std.U8)
  :
  Result Std.U8
  := do
  loop
    (fun (iter1, byte1) => params.Suite.byte_loop0.body self iter1 byte1)
    (iter, byte)

/-- [rime::params::{rime::params::Suite}::byte]: loop body 1:
    Source: 'rime/src/params.rs' -/
@[rust_loop_body]
def _root_.rime.params.Suite.byte_loop1.body
  (self : params.Suite) (iter : core.ops.range.Range Std.Usize) (byte : Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done byte)
  | some a =>
    let s ← Array.index_usize params.SUITES a
    let b ← params.Suite.Insts.CoreCmpPartialEqSuite.eq s self
    if b
    then
      let i ← lift (UScalar.cast .U8 a)
      let byte1 ← i + 1#u8
      ok (cont (iter1, byte1))
    else ok (cont (iter1, byte))

/-- [rime::params::{rime::params::Suite}::byte]: loop 1:
    Source: 'rime/src/params.rs' -/
@[rust_loop]
def _root_.rime.params.Suite.byte_loop1
  (iter : core.ops.range.Range Std.Usize) (self : params.Suite) (byte : Std.U8)
  :
  Result Std.U8
  := do
  loop
    (fun (iter1, byte1) => params.Suite.byte_loop1.body self iter1 byte1)
    (iter, byte)

/-- [rime::params::{rime::params::Suite}::byte]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.byte (self : params.Suite) : Result Std.U8 := do
  let s ← lift (Array.to_slice params.LATER)
  let i := Slice.len s
  let byte ← params.Suite.byte_loop0 { start := 0#usize, «end» := i } self 0#u8
  let s1 ← lift (Array.to_slice params.SUITES)
  let i1 := Slice.len s1
  params.Suite.byte_loop1 { start := 0#usize, «end» := i1 } self byte

/-- [rime::params::{rime::params::Row}::coin_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.coin_len (self : params.Row) : Result Std.Usize := do
  let b ← params.Suite.seeded self.suite
  if b
  then ok 96#usize
  else ok 64#usize

/-- [rime::params::KEM]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime.params.KEM : Std.Usize := 1568#usize

/-- [rime::params::{rime::params::Row}::response_len]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.response_len (self : params.Row) : Result Std.Usize := do
  736#usize * self.level.l

/-- Trait implementation: [rime::params::{impl core::clone::Clone for rime::params::Level}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Level.Insts.CoreCloneClone : core.clone.Clone params.Level := {
  clone := params.Level.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime::params::{impl core::marker::Copy for rime::params::Level}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Level.Insts.CoreMarkerCopy : core.marker.Copy params.Level := {
  cloneInst := params.Level.Insts.CoreCloneClone
}

/-- Trait implementation: [rime::params::{impl core::marker::StructuralPartialEq for rime::params::Level}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Level.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Level := {
}

/-- [rime::params::{impl core::cmp::PartialEq<rime::params::Level> for rime::params::Level}::eq]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Level.Insts.CoreCmpPartialEqLevel.eq
  (self : params.Level) (other : params.Level) : Result Bool := do
  if self.eta = other.eta
  then
    if self.spread = other.spread
    then
      if self.cap = other.cap
      then
        if self.filter = other.filter
        then
          if self.k = other.k
          then
            if self.l = other.l
            then
              if self.tau = other.tau
              then ok (self.hash = other.hash)
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [rime::params::{impl core::cmp::PartialEq<rime::params::Level> for rime::params::Level}]
    Source: 'rime/src/params.rs' -/
@[reducible]
impl_def params.Level.Insts.CoreCmpPartialEqLevel : core.cmp.PartialEq
  params.Level params.Level := {
  eq := params.Level.Insts.CoreCmpPartialEqLevel.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Level.Insts.CoreCmpPartialEqLevel
}

/-- [rime::params::{impl core::cmp::Eq for rime::params::Level}::assert_fields_are_eq]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Level.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Level) : Result Unit := do
  ok ()

/-- Trait implementation: [rime::params::{impl core::cmp::Eq for rime::params::Level}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Level.Insts.CoreCmpEq : core.cmp.Eq params.Level := {
  partialEqInst := params.Level.Insts.CoreCmpPartialEqLevel
  assert_fields_are_eq := params.Level.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime::params::{impl core::fmt::Debug for rime::params::Level}::fmt]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Level.Insts.CoreFmtDebug.fmt
  (self : params.Level) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.k
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.l
  let dyn2 := Dyn.mk _ core.fmt.DebugI32 self.eta
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.tau
  let dyn4 := Dyn.mk _ core.fmt.DebugUsize self.hash
  let dyn5 := Dyn.mk _ core.fmt.DebugI128 self.spread
  let dyn6 := Dyn.mk _ core.fmt.DebugI64 self.cap
  let dyn7 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugI64) self.filter
  let values :=
    Array.to_slice
      (Array.make 8#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6, dyn7 ])
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        Rust.toStr "k", Rust.toStr "l", Rust.toStr "eta", Rust.toStr "tau", Rust.toStr "hash", Rust.toStr
        "spread", Rust.toStr "cap", Rust.toStr "filter"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Level") s values

/-- Trait implementation: [rime::params::{impl core::fmt::Debug for rime::params::Level}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Level.Insts.CoreFmtDebug : core.fmt.Debug params.Level := {
  fmt := params.Level.Insts.CoreFmtDebug.fmt
}

/-- [rime::params::{impl core::clone::Clone for rime::params::Form}::clone]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Form.Insts.CoreCloneClone.clone
  (self : params.Form) : Result params.Form := do
  ok self

/-- Trait implementation: [rime::params::{impl core::clone::Clone for rime::params::Form}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Form.Insts.CoreCloneClone : core.clone.Clone params.Form := {
  clone := params.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime::params::{impl core::marker::Copy for rime::params::Form}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Form.Insts.CoreMarkerCopy : core.marker.Copy params.Form := {
  cloneInst := params.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [rime::params::{impl core::marker::StructuralPartialEq for rime::params::Form}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Form := {
}

/-- [rime::params::{impl core::cmp::Eq for rime::params::Form}::assert_fields_are_eq]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [rime::params::{impl core::cmp::Eq for rime::params::Form}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Form.Insts.CoreCmpEq : core.cmp.Eq params.Form := {
  partialEqInst := params.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := params.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime::params::{impl core::fmt::Debug for rime::params::Form}::fmt]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Form.Insts.CoreFmtDebug.fmt
  (self : params.Form) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | params.Form.Masked => core.fmt.Formatter.write_str f (Rust.toStr "Masked")
  | params.Form.Flags => core.fmt.Formatter.write_str f (Rust.toStr "Flags")
  | params.Form.Open => core.fmt.Formatter.write_str f (Rust.toStr "Open")
  | params.Form.Stamped => core.fmt.Formatter.write_str f (Rust.toStr "Stamped")
  | params.Form.Plain => core.fmt.Formatter.write_str f (Rust.toStr "Plain")
  | params.Form.Clear => core.fmt.Formatter.write_str f (Rust.toStr "Clear")

/-- Trait implementation: [rime::params::{impl core::fmt::Debug for rime::params::Form}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Form.Insts.CoreFmtDebug : core.fmt.Debug params.Form := {
  fmt := params.Form.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [rime::params::{impl core::clone::Clone for rime::params::Suite}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Suite.Insts.CoreCloneClone : core.clone.Clone params.Suite := {
  clone := params.Suite.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime::params::{impl core::marker::Copy for rime::params::Suite}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Suite.Insts.CoreMarkerCopy : core.marker.Copy params.Suite := {
  cloneInst := params.Suite.Insts.CoreCloneClone
}

/-- Trait implementation: [rime::params::{impl core::marker::StructuralPartialEq for rime::params::Suite}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Suite.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Suite := {
}

/-- Trait implementation: [rime::params::{impl core::cmp::PartialEq<rime::params::Suite> for rime::params::Suite}]
    Source: 'rime/src/params.rs' -/
@[reducible]
impl_def params.Suite.Insts.CoreCmpPartialEqSuite : core.cmp.PartialEq
  params.Suite params.Suite := {
  eq := params.Suite.Insts.CoreCmpPartialEqSuite.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Suite.Insts.CoreCmpPartialEqSuite
}

/-- [rime::params::{impl core::cmp::Eq for rime::params::Suite}::assert_fields_are_eq]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Suite) : Result Unit := do
  ok ()

/-- Trait implementation: [rime::params::{impl core::cmp::Eq for rime::params::Suite}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Suite.Insts.CoreCmpEq : core.cmp.Eq params.Suite := {
  partialEqInst := params.Suite.Insts.CoreCmpPartialEqSuite
  assert_fields_are_eq := params.Suite.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime::params::{impl core::fmt::Debug for rime::params::Suite}::fmt::__OFFSET]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.DebugSuite.fmt.__OFFSET : Array Std.Usize 20#usize :=
  Array.make 20#usize [
    0#usize, 8#usize, 15#usize, 23#usize, 30#usize, 40#usize, 50#usize,
    61#usize, 72#usize, 78#usize, 87#usize, 95#usize, 103#usize, 110#usize,
    117#usize, 124#usize, 132#usize, 140#usize, 153#usize, 166#usize
    ]

/-- [rime::params::{impl core::fmt::Debug for rime::params::Suite}::fmt::__NAMES]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime.params.DebugSuite.fmt.__NAMES : Str :=
  Rust.toStr
    "Masked65Flags65Masked87Flags87Gaussian65Gaussian87Estimates65Estimates87Open65Stamped87Seeded65Seeded87Plain87Clear65Clear87Shaped65Shaped87ShapedFlags65ShapedFlags87"

/-- [rime::params::{impl core::fmt::Debug for rime::params::Suite}::fmt]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Suite.Insts.CoreFmtDebug.fmt
  (self : params.Suite) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let self1 := read_discriminant self
  let __d ← lift (IScalar.hcast .Usize self1)
  let s ← lift (Array.to_slice params.DebugSuite.fmt.__OFFSET)
  core.fmt.Formatter.debug_c_like_enum_write_str f
    params.DebugSuite.fmt.__NAMES s __d

/-- Trait implementation: [rime::params::{impl core::fmt::Debug for rime::params::Suite}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Suite.Insts.CoreFmtDebug : core.fmt.Debug params.Suite := {
  fmt := params.Suite.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [rime::params::{impl core::marker::Copy for rime::params::Place}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Place.Insts.CoreMarkerCopy : core.marker.Copy params.Place := {
  cloneInst := params.Place.Insts.CoreCloneClone
}

/-- Trait implementation: [rime::params::{impl core::clone::Clone for rime::params::Row}]
    Source: 'rime/src/params.rs' -/
@[reducible]
def _root_.rime.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- [rime::params::{rime::params::Row}::attempts]:
    Source: 'rime/src/params.rs' -/
def _root_.rime.params.Row.impl.attempts (self : params.Row) : Result Std.Usize := do
  ok self.attempts

end rime
