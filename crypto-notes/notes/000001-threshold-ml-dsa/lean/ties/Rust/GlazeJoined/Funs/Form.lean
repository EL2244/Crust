-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::form::{glaze_joined::form::Params}::layer]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.layer (self : form.Params) : Result Std.Usize := do
  self.width + self.points

/-- [glaze_joined::form::{glaze_joined::form::Params}::degree]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.degree (self : form.Params) : Result Std.Usize := do
  let i ← form.Params.layer self
  let i1 ← i - 1#usize
  let i2 ← 2#usize * i1
  let i3 ← i2 + self.width
  i3 - 1#usize

/-- [glaze_joined::form::{glaze_joined::form::Params}::mask_columns]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.mask_columns (self : form.Params) : Result Std.Usize := do
  let i ← form.Params.degree self
  let i1 ← i + 1#usize
  let i2 ← i1 - self.points
  core.num.Usize.div_ceil i2 self.width

/-- [glaze_joined::form::{glaze_joined::form::Params}::cap_bytes]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.cap_bytes (self : form.Params) : Result Std.Usize := do
  let i ← self.log_leaves - 5#u32
  self.digest <<< i

/-- [glaze_joined::form::{glaze_joined::form::Params}::columns]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.columns (self : form.Params) : Result Std.Usize := do
  let i ← 1#usize + self.rows
  let i1 ← form.Params.mask_columns self
  let i2 ← self.combinations * i1
  i + i2

/-- [glaze_joined::form::{glaze_joined::form::Params}::test_length]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.test_length (self : form.Params) : Result Std.Usize := do
  let i ← form.Params.columns self
  let i1 ← core.num.Usize.div_ceil i self.layers
  i1 + self.positions

/-- [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Form}::clone]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.Insts.CoreCloneClone.clone
  (self : form.Form) : Result form.Form := do
  ok self

/-- Trait implementation: [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Form}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Form.Insts.CoreCloneClone : core.clone.Clone form.Form := {
  clone := form.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::Copy for glaze_joined::form::Form}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Form.Insts.CoreMarkerCopy : core.marker.Copy form.Form := {
  cloneInst := form.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::StructuralPartialEq for glaze_joined::form::Form}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq form.Form := {
}

/-- [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Form> for glaze_joined::form::Form}::eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.Insts.CoreCmpPartialEqForm.eq
  (self : form.Form) (other : form.Form) : Result Bool := do
  if self.kind = other.kind
  then ok (self.level = other.level)
  else ok false

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Form> for glaze_joined::form::Form}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
impl_def form.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq form.Form
  form.Form := {
  eq := form.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    form.Form.Insts.CoreCmpPartialEqForm
}

/-- [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Form}::assert_fields_are_eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : form.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Form}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Form.Insts.CoreCmpEq : core.cmp.Eq form.Form := {
  partialEqInst := form.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := form.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_joined::form::PLAIN]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.form.PLAIN : Std.U8 := 1#u8

/-- [glaze_joined::form::BOUND]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.form.BOUND : Std.U8 := 2#u8

/-- [glaze_joined::form::LATE]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.form.LATE : Std.U8 := 3#u8

/-- [glaze_joined::form::TOSSED]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.form.TOSSED : Std.U8 := 4#u8

/-- [glaze_joined::form::{glaze_joined::form::Form}::PLAIN]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.Form.PLAIN : form.Form := { kind := form.PLAIN, level := 192#u8 }

/-- [glaze_joined::form::{glaze_joined::form::Form}::TOSSED]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.Form.TOSSED : form.Form := { kind := form.TOSSED, level := 192#u8 }

/-- [glaze_joined::form::NARROW_BLOCK]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.NARROW_BLOCK : form.Params :=
  {
    digest := 48#usize,
    width := 17#usize,
    rows := 49#usize,
    layers := 2#usize,
    points := 5#usize,
    combinations := 5#usize,
    log_leaves := 14#u32,
    positions := 21#usize,
    tests := 17#usize,
    work := (Array.make 2#usize [ 8#u32, 14#u32 ])
  }

/-- [glaze_joined::form::WIDE_BLOCK]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.WIDE_BLOCK : form.Params :=
  {
    form.NARROW_BLOCK
      with
      digest := 64#usize,
      points := 6#usize,
      combinations := 6#usize,
      positions := 26#usize,
      tests := 19#usize
  }

/-- [glaze_joined::form::NARROW]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.NARROW : form.Layout :=
  {
    block := form.NARROW_BLOCK,
    key := { form.NARROW_BLOCK with rows := 76#usize, layers := 3#usize },
    test :=
      {
        rows := 70#usize,
        sigma := 7873920#i64,
        bound := 5251282789294080#i64,
        z_bits := 26#u32,
        per_square := 16605880064005514135954460904090#i128,
        log_m := 3423214029581706102431583160434#i128
      }
  }

/-- [glaze_joined::form::WIDE]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.WIDE : form.Layout :=
  {
    block := form.WIDE_BLOCK,
    key := { form.WIDE_BLOCK with rows := 76#usize, layers := 3#usize },
    test :=
      {
        form.NARROW.test
          with
          rows := 82#usize,
          bound := 6151502696030208#i64,
          log_m := 3684921608320933779660887482483#i128
      }
  }

/-- [glaze_joined::form::{glaze_joined::form::Form}::layout]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.layout (self : form.Form) : Result (Option form.Layout) := do
  if 1#u8 <= self.kind
  then
    if self.kind <= 4#u8
    then
      match self.level with
      | 192#uscalar => ok (some form.NARROW)
      | _ =>
        if 1#u8 <= self.kind
        then
          if self.kind <= 3#u8
          then
            match self.level with
            | 228#uscalar => ok (some form.WIDE)
            | _ => ok none
          else ok none
        else ok none
    else
      if 1#u8 <= self.kind
      then
        if self.kind <= 3#u8
        then
          match self.level with
          | 228#uscalar => ok (some form.WIDE)
          | _ => ok none
        else ok none
      else ok none
  else
    if 1#u8 <= self.kind
    then
      if self.kind <= 3#u8
      then
        match self.level with
        | 228#uscalar => ok (some form.WIDE)
        | _ => ok none
      else ok none
    else ok none

/-- [glaze_joined::form::{glaze_joined::form::Form}::secret]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.secret (self : form.Form) : Result Std.Usize := do
  if self.kind = form.BOUND
  then ok 64#usize
  else
    if self.kind = form.LATE
    then ok 64#usize
    else if self.level = 228#u8
         then ok 64#usize
         else ok 32#usize

/-- [glaze_joined::form::{glaze_joined::form::Form}::tossed]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.tossed (self : form.Form) : Result Bool := do
  ok (self.kind = form.TOSSED)

/-- [glaze_joined::form::{glaze_joined::form::Form}::bare]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.bare (self : form.Form) : Result Bool := do
  if self.kind = form.PLAIN
  then ok true
  else form.Form.tossed self

/-- [glaze_joined::form::TOSSED_BLOCK]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.form.TOSSED_BLOCK : form.Params :=
  {
    form.NARROW_BLOCK
      with
      width := 15#usize,
      rows := 55#usize,
      layers := 4#usize,
      log_leaves := 13#u32,
      positions := 10#usize,
      tests := 9#usize,
      work := (Array.make 2#usize [ 8#u32, 0#u32 ])
  }

/-- [glaze_joined::form::{glaze_joined::form::Form}::block]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Form.block (self : form.Form) : Result (Option form.Params) := do
  let o ← form.Form.layout self
  match o with
  | none => ok none
  | some layout =>
    let b ← form.Form.tossed self
    if b
    then ok (some form.TOSSED_BLOCK)
    else ok (some layout.block)

/-- [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Params}::clone]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.Insts.CoreCloneClone.clone
  (self : form.Params) : Result form.Params := do
  ok self

/-- Trait implementation: [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Params}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Params.Insts.CoreCloneClone : core.clone.Clone form.Params := {
  clone := form.Params.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::Copy for glaze_joined::form::Params}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Params.Insts.CoreMarkerCopy : core.marker.Copy form.Params := {
  cloneInst := form.Params.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::StructuralPartialEq for glaze_joined::form::Params}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Params.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq form.Params := {
}

/-- [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Params> for glaze_joined::form::Params}::eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.Insts.CoreCmpPartialEqParams.eq
  (self : form.Params) (other : form.Params) : Result Bool := do
  if self.log_leaves = other.log_leaves
  then
    if self.digest = other.digest
    then
      if self.width = other.width
      then
        if self.rows = other.rows
        then
          if self.layers = other.layers
          then
            if self.points = other.points
            then
              if self.combinations = other.combinations
              then
                if self.positions = other.positions
                then
                  if self.tests = other.tests
                  then
                    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32
                      self.work other.work
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Params> for glaze_joined::form::Params}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
impl_def form.Params.Insts.CoreCmpPartialEqParams : core.cmp.PartialEq
  form.Params form.Params := {
  eq := form.Params.Insts.CoreCmpPartialEqParams.eq
  ne := core.cmp.PartialEq.ne.trait_default
    form.Params.Insts.CoreCmpPartialEqParams
}

/-- [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Params}::assert_fields_are_eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.Insts.CoreCmpEq.assert_fields_are_eq
  (self : form.Params) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Params}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Params.Insts.CoreCmpEq : core.cmp.Eq form.Params := {
  partialEqInst := form.Params.Insts.CoreCmpPartialEqParams
  assert_fields_are_eq := form.Params.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_joined::form::{glaze_joined::form::Params}::most_nodes]: loop body 0:
    Source: 'glaze/joined/src/form.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.form.Params.most_nodes_loop.body
  (self : form.Params) (count : Std.Usize) (above : Std.Usize)
  (depth : Std.U32) :
  Result (ControlFlow (Std.Usize × Std.Usize × Std.U32) Std.Usize)
  := do
  if depth < self.log_leaves
  then
    let i ← 2#usize * above
    let here ←
      if i < self.positions
      then 2#usize * above
      else ok self.positions
    let i1 ← 2#usize * above
    let i2 ← count + i1
    let count1 ← i2 - here
    let depth1 ← depth + 1#u32
    ok (cont (count1, here, depth1))
  else ok (done count)

/-- [glaze_joined::form::{glaze_joined::form::Params}::most_nodes]: loop 0:
    Source: 'glaze/joined/src/form.rs' -/
@[rust_loop]
def _root_.glaze_joined.form.Params.most_nodes_loop
  (self : form.Params) (count : Std.Usize) (above : Std.Usize)
  (depth : Std.U32) :
  Result Std.Usize
  := do
  loop
    (fun (count1, above1, depth1) => form.Params.most_nodes_loop.body self
      count1 above1 depth1)
    (count, above, depth)

/-- [glaze_joined::form::{glaze_joined::form::Params}::most_nodes]:
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Params.most_nodes (self : form.Params) : Result Std.Usize := do
  form.Params.most_nodes_loop self 0#usize 1#usize 0#u32

/-- [glaze_joined::form::{glaze_joined::form::Params}::fixed_bits]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Params.fixed_bits (self : form.Params) : Result Std.Usize := do
  let i ← form.Params.columns self
  let i1 ← i - self.combinations
  let i2 ← self.layers * self.positions
  let i3 ← i1 + i2
  let values ← self.points * i3
  let i4 ← self.positions * self.layers
  let opened ← i4 * self.width
  let i5 ← form.Params.test_length self
  let tested ← self.tests * i5
  let i6 ← 8#usize * self.digest
  let i7 ← i6 + 64#usize
  let i8 ← form.Params.degree self
  let i9 ← self.combinations * i8
  let i10 ← tested + i9
  let i11 ← i10 + values
  let i12 ← i11 + opened
  let i13 ← 44#usize * i12
  i7 + i13

/-- [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Test}::clone]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Test.Insts.CoreCloneClone.clone
  (self : form.Test) : Result form.Test := do
  ok self

/-- Trait implementation: [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Test}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Test.Insts.CoreCloneClone : core.clone.Clone form.Test := {
  clone := form.Test.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::Copy for glaze_joined::form::Test}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Test.Insts.CoreMarkerCopy : core.marker.Copy form.Test := {
  cloneInst := form.Test.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::StructuralPartialEq for glaze_joined::form::Test}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Test.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq form.Test := {
}

/-- [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Test> for glaze_joined::form::Test}::eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Test.Insts.CoreCmpPartialEqTest.eq
  (self : form.Test) (other : form.Test) : Result Bool := do
  if self.sigma = other.sigma
  then
    if self.bound = other.bound
    then
      if self.z_bits = other.z_bits
      then
        if self.per_square = other.per_square
        then
          if self.log_m = other.log_m
          then ok (self.rows = other.rows)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Test> for glaze_joined::form::Test}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
impl_def form.Test.Insts.CoreCmpPartialEqTest : core.cmp.PartialEq form.Test
  form.Test := {
  eq := form.Test.Insts.CoreCmpPartialEqTest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    form.Test.Insts.CoreCmpPartialEqTest
}

/-- [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Test}::assert_fields_are_eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Test.Insts.CoreCmpEq.assert_fields_are_eq
  (self : form.Test) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Test}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Test.Insts.CoreCmpEq : core.cmp.Eq form.Test := {
  partialEqInst := form.Test.Insts.CoreCmpPartialEqTest
  assert_fields_are_eq := form.Test.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Layout}::clone]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Layout.Insts.CoreCloneClone.clone
  (self : form.Layout) : Result form.Layout := do
  ok self

/-- Trait implementation: [glaze_joined::form::{impl core::clone::Clone for glaze_joined::form::Layout}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Layout.Insts.CoreCloneClone : core.clone.Clone form.Layout := {
  clone := form.Layout.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::Copy for glaze_joined::form::Layout}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Layout.Insts.CoreMarkerCopy : core.marker.Copy form.Layout := {
  cloneInst := form.Layout.Insts.CoreCloneClone
}

/-- [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Layout> for glaze_joined::form::Layout}::eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Layout.Insts.CoreCmpPartialEqLayout.eq
  (self : form.Layout) (other : form.Layout) : Result Bool := do
  let b ← form.Params.Insts.CoreCmpPartialEqParams.eq self.block other.block
  if b
  then
    let b1 ← form.Params.Insts.CoreCmpPartialEqParams.eq self.key other.key
    if b1
    then form.Test.Insts.CoreCmpPartialEqTest.eq self.test other.test
    else ok false
  else ok false

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::PartialEq<glaze_joined::form::Layout> for glaze_joined::form::Layout}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
impl_def form.Layout.Insts.CoreCmpPartialEqLayout : core.cmp.PartialEq
  form.Layout form.Layout := {
  eq := form.Layout.Insts.CoreCmpPartialEqLayout.eq
  ne := core.cmp.PartialEq.ne.trait_default
    form.Layout.Insts.CoreCmpPartialEqLayout
}

/-- Trait implementation: [glaze_joined::form::{impl core::marker::StructuralPartialEq for glaze_joined::form::Layout}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Layout.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq form.Layout := {
}

/-- [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Layout}::assert_fields_are_eq]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Layout.Insts.CoreCmpEq.assert_fields_are_eq
  (self : form.Layout) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_joined::form::{impl core::cmp::Eq for glaze_joined::form::Layout}]
    Source: 'glaze/joined/src/form.rs' -/
@[reducible]
def _root_.glaze_joined.form.Layout.Insts.CoreCmpEq : core.cmp.Eq form.Layout := {
  partialEqInst := form.Layout.Insts.CoreCmpPartialEqLayout
  assert_fields_are_eq := form.Layout.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_joined::form::{glaze_joined::form::Layout}::proof_front]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Layout.proof_front (self : form.Layout) : Result Std.Usize := do
  let i ← 267#usize + self.test.rows
  let i1 ← i + 133#usize
  let i2 ← 44#usize * i1
  let i3 ← i2 + 256#usize
  let i4 ← lift (UScalar.cast .Usize self.test.z_bits)
  let i5 ← i4 * self.test.rows
  let i6 ← i3 + i5
  let sent ← i6 + 215#usize
  let i7 ← form.Params.fixed_bits self.block
  let i8 ← i7 + sent
  core.num.Usize.div_ceil i8 8#usize

/-- [glaze_joined::form::{glaze_joined::form::Layout}::most_proof]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Layout.most_proof (self : form.Layout) : Result Std.Usize := do
  let i ← form.Layout.proof_front self
  let i1 ← form.Params.most_nodes self.block
  let i2 ← i1 * self.block.digest
  i + i2

/-- [glaze_joined::form::{glaze_joined::form::Layout}::key_proof]:
    Source: 'glaze/joined/src/form.rs' -/
def _root_.glaze_joined.form.Layout.key_proof (self : form.Layout) : Result Std.Usize := do
  let i ← form.Params.fixed_bits self.key
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let i2 ← form.Params.most_nodes self.key
  let i3 ← i2 * self.key.digest
  i1 + i3

end glaze_joined
