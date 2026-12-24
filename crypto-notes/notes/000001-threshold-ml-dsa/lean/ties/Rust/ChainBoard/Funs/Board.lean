-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
import Rust.ChainBoard.Funs.AllocSrcAlloc
import Rust.ChainBoard.Funs.AllocSrcSync
import Rust.ChainBoard.Funs.CoreSrcArrayEquality
import Rust.ChainBoard.Funs.CoreSrcCommittee
import Rust.ChainBoard.Funs.CoreSrcOption
import Rust.ChainBoard.Funs.CoreSrcTuple
import Rust.ChainBoard.Funs.Cover
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_prepared::board::CONTEXT]
    Source: 'prepared/src/board.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.board.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      115#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 120#u8, 45#u8, 112#u8,
      114#u8, 101#u8, 112#u8, 97#u8, 114#u8, 101#u8, 100#u8, 47#u8, 101#u8,
      110#u8, 116#u8, 114#u8, 121#u8
      ])

/-- [chain_prepared::board::LARGE]
    Source: 'prepared/src/board.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.board.LARGE : Std.Usize := 4700#usize

/-- [chain_prepared::board::BLIND]
    Source: 'prepared/src/board.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.board.BLIND : Std.Usize := 64#usize

/-- [chain_prepared::board::SKIPPED]
    Source: 'prepared/src/board.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.board.SKIPPED : Std.U64 := 16#u64

/-- [chain_prepared::board::COVER]
    Source: 'prepared/src/board.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.board.COVER : Result Std.Usize := do
  let i ← 4#usize * varve.wire.DIGEST
  let i1 ← i + 32#usize
  let i2 ← varve.setup.COIN
  let i3 ← i2 / 2#usize
  let i4 ← i3 * 3#usize
  i1 + i4

/-- [chain_prepared::board::ENTRIES]
    Source: 'prepared/src/board.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.board.ENTRIES : Std.Usize := 1024#usize

/-- [chain_prepared::board::only]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.only (j : Std.U16) : Result Std.U128 := do
  let i ← j - 1#u16
  1#u128 <<< i

/-- [chain_prepared::board::spread]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.spread (f : Std.Usize) (values : Std.Usize) : Result Std.Usize := do
  let i ← varve.open.columns f values
  varve.field.packed_len i

/-- [chain_prepared::board::max_part]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.max_part
  (setup : varve.setup.Setup) (step : Std.U8) : Result Std.Usize := do
  let i ← 1#isize + 1#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  if step = i1
  then
    let i2 ← varve.setup.Plan.pairs_len setup.plan
    let i3 ← varve.setup.COIN
    let i4 ← i2 + i3
    let i5 ← i4 + board.BLIND
    let i6 ← varve.field.packed_len i5
    varve.wire.CAPSULE + i6
  else
    let i2 ← 1#isize + 7#isize
    let i3 ← lift (IScalar.hcast .U8 i2)
    if step = i3
    then
      let i4 ← varve.setup.WIDTH * setup.n
      let i5 ← varve.setup.Plan.rows setup.plan
      let i6 ← i4 * i5
      let i7 ← varve.setup.Plan.rows setup.plan
      let i8 ← i7 + 1#usize
      let i9 ← varve.setup.Plan.pad_at setup.plan i8
      let i10 ← setup.f * i9
      let i11 ← i6 + i10
      board.spread setup.f i11
    else
      let i4 ← 17#isize + 1#isize
      let i5 ← lift (IScalar.hcast .U8 i4)
      if step = i5
      then
        let i6 ← varve_keys.secret.SQUARES
        let i7 ← i6 + varve_keys.secret.DIGITS
        let i8 ← setup.plan.count * i7
        let i9 ← setup.t - setup.f
        let drawn ← core.num.Usize.div_ceil i8 i9
        let i10 ← drawn + board.BLIND
        let i11 ← varve.field.packed_len i10
        let i12 ← 2#usize * i11
        varve.wire.CAPSULE + i12
      else
        let i6 ← 17#isize + 3#isize
        let i7 ← lift (IScalar.hcast .U8 i6)
        if step = i7
        then
          let i8 ← varve_keys.secret.SQUARES
          let i9 ← setup.plan.count * i8
          board.spread setup.f i9
        else
          let i8 ← 17#isize + 8#isize
          let i9 ← lift (IScalar.hcast .U8 i8)
          if step = i9
          then
            let i10 ← varve_keys.ring.VECTOR + varve.setup.TAIL
            let i11 ← setup.plan.count * i10
            board.spread setup.f i11
          else ok 0#usize

/-- [chain_prepared::board::max_body]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.max_body
  (setup : varve.setup.Setup) (step : Std.U8) : Result Std.Usize := do
  let i ← 1#isize + 0#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  if step = i1
  then let i2 ← 2#usize * board.LARGE
       varve.wire.CAPSULE + i2
  else
    let i2 ← 1#isize + 3#isize
    let i3 ← lift (IScalar.hcast .U8 i2)
    if step = i3
    then
      let i4 ← 1#isize + 1#isize
      let i5 ← lift (IScalar.hcast .U8 i4)
      let i6 ← board.max_part setup i5
      let i7 ← varve.wire.DIGEST + i6
      setup.f * i7
    else
      let i4 ← 1#isize + 4#isize
      let i5 ← lift (IScalar.hcast .U8 i4)
      if step = i5
      then
        let i6 ← varve.setup.Plan.pairs_len setup.plan
        let i7 ← varve.field.packed_len i6
        let i8 ← varve.wire.CAPSULE + i7
        setup.f * i8
      else
        let i6 ← 1#isize + 7#isize
        let i7 ← lift (IScalar.hcast .U8 i6)
        if step = i7
        then
          let i8 ← varve.setup.Plan.rows setup.plan
          let i9 ← varve.setup.WIDTH * i8
          let i10 ← i9 * setup.f
          varve.field.packed_len i10
        else
          let i8 ← 1#isize + 8#isize
          let i9 ← lift (IScalar.hcast .U8 i8)
          if step = i9
          then
            let i10 ← 1#isize + 7#isize
            let i11 ← lift (IScalar.hcast .U8 i10)
            board.max_part setup i11
          else
            let i10 ← 17#isize + 4#isize
            let i11 ← lift (IScalar.hcast .U8 i10)
            if step = i11
            then
              let i12 ← 17#isize + 3#isize
              let i13 ← lift (IScalar.hcast .U8 i12)
              let i14 ← board.max_part setup i13
              varve.wire.DIGEST + i14
            else
              let i12 ← 17#isize + 7#isize
              let i13 ← lift (IScalar.hcast .U8 i12)
              if step = i13
              then
                let i14 ← setup.plan.count * varve_keys.secret.DIGITS
                varve.field.packed_len i14
              else
                let i14 ← 17#isize + 9#isize
                let i15 ← lift (IScalar.hcast .U8 i14)
                if step = i15
                then
                  let i16 ← 17#isize + 8#isize
                  let i17 ← lift (IScalar.hcast .U8 i16)
                  board.max_part setup i17
                else
                  let i16 ← 3#usize * setup.n
                  let i17 ← i16 * board.BLIND
                  let i18 ← varve.field.packed_len i17
                  varve.wire.CAPSULE + i18

/-- [chain_prepared::board::max_head]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.max_head
  (setup : varve.setup.Setup) (step : Std.U8) : Result Std.Usize := do
  let i ← varve.wire.DIGEST * setup.n
  let i1 ← 8#usize + i
  let i2 ← board.max_body setup step
  let i3 ← i1 + i2
  i3 + board.LARGE

/-- [chain_prepared::board::max_stored]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.max_stored
  (setup : varve.setup.Setup) (size : Std.U32) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize size)
  let i1 ← i + 4#usize
  let i2 ← 1#usize + varve.wire.CAPSULE
  let i3 ← 2#usize * varve.wire.VERIFYING
  let i4 ← i2 + i3
  let i5 ← setup.n * i4
  i1 + i5

/-- [chain_prepared::board::bound]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.bound (step : Std.U8) : Result Bool := do
  let i ← 1#isize + 1#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  if step = i1
  then ok true
  else
    let i2 ← 17#isize + 1#isize
    let i3 ← lift (IScalar.hcast .U8 i2)
    if step = i3
    then ok true
    else
      let i4 ← 17#isize + 3#isize
      let i5 ← lift (IScalar.hcast .U8 i4)
      ok (step = i5)

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Post}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Post.Insts.CoreCloneClone.clone
  (self : board.Post) : Result board.Post := do
  ok self

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Post}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Post.Insts.CoreCloneClone : core.clone.Clone board.Post := {
  clone := board.Post.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::Copy for chain_prepared::board::Post}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Post.Insts.CoreMarkerCopy : core.marker.Copy board.Post := {
  cloneInst := board.Post.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::StructuralPartialEq for chain_prepared::board::Post}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Post.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.Post := {
}

/-- [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Post> for chain_prepared::board::Post}::eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Post.Insts.CoreCmpPartialEqPost.eq
  (self : board.Post) (other : board.Post) : Result Bool := do
  if self.step = other.step
  then
    if self.size = other.size
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.digest
        other.digest
    else ok false
  else ok false

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Post> for chain_prepared::board::Post}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Post.Insts.CoreCmpPartialEqPost : core.cmp.PartialEq board.Post
  board.Post := {
  eq := board.Post.Insts.CoreCmpPartialEqPost.eq
  ne := core.cmp.PartialEq.ne.trait_default
    board.Post.Insts.CoreCmpPartialEqPost
}

/-- [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Post}::assert_fields_are_eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Post.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.Post) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Post}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Post.Insts.CoreCmpEq : core.cmp.Eq board.Post := {
  partialEqInst := board.Post.Insts.CoreCmpPartialEqPost
  assert_fields_are_eq := board.Post.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Place}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Place.Insts.CoreCloneClone.clone
  (self : board.Place) : Result board.Place := do
  ok self

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Place}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Place.Insts.CoreCloneClone : core.clone.Clone board.Place := {
  clone := board.Place.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::Copy for chain_prepared::board::Place}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Place.Insts.CoreMarkerCopy : core.marker.Copy board.Place := {
  cloneInst := board.Place.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::StructuralPartialEq for chain_prepared::board::Place}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Place.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.Place := {
}

/-- [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Place> for chain_prepared::board::Place}::eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Place.Insts.CoreCmpPartialEqPlace.eq
  (self : board.Place) (other : board.Place) : Result Bool := do
  let b ← board.Post.Insts.CoreCmpPartialEqPost.eq self.post other.post
  if b
  then
    if self.heads = other.heads
    then
      if self.owed = other.owed
      then
        let b1 ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqU32
            (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8))
            self.show other.show
        if b1
        then ok (self.bundles = other.bundles)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Place> for chain_prepared::board::Place}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Place.Insts.CoreCmpPartialEqPlace : core.cmp.PartialEq
  board.Place board.Place := {
  eq := board.Place.Insts.CoreCmpPartialEqPlace.eq
  ne := core.cmp.PartialEq.ne.trait_default
    board.Place.Insts.CoreCmpPartialEqPlace
}

/-- [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Place}::assert_fields_are_eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Place.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.Place) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Place}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Place.Insts.CoreCmpEq : core.cmp.Eq board.Place := {
  partialEqInst := board.Place.Insts.CoreCmpPartialEqPlace
  assert_fields_are_eq := board.Place.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Entry}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.Insts.CoreCloneClone.clone
  (self : board.Entry) : Result board.Entry := do
  match self with
  | board.Entry.Post __self_0 __self_1 __self_2 __self_3 =>
    let i ← lift (core.clone.impls.CloneU16.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU16.clone __self_1)
    let p ← board.Post.Insts.CoreCloneClone.clone __self_2
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_3
    ok (board.Entry.Post i i1 p b)
  | board.Entry.Heads __self_0 __self_1 __self_2 __self_3 __self_4 =>
    let i ← lift (core.clone.impls.CloneU16.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU16.clone __self_1)
    let i2 ← lift (core.clone.impls.CloneU128.clone __self_2)
    let i3 ← lift (core.clone.impls.CloneU128.clone __self_3)
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_4
    ok (board.Entry.Heads i i1 i2 i3 b)
  | board.Entry.Show __self_0 __self_1 __self_2 __self_3 __self_4 =>
    let i ← lift (core.clone.impls.CloneU16.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU16.clone __self_1)
    let i2 ← lift (core.clone.impls.CloneU32.clone __self_2)
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_3
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_4
    ok (board.Entry.Show i i1 i2 a b)
  | board.Entry.Bundles __self_0 __self_1 __self_2 __self_3 =>
    let i ← lift (core.clone.impls.CloneU16.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU16.clone __self_1)
    let i2 ← lift (core.clone.impls.CloneU128.clone __self_2)
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_3
    ok (board.Entry.Bundles i i1 i2 b)
  | board.Entry.Root __self_0 __self_1 __self_2 =>
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_0
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_2
    ok (board.Entry.Root a b b1)

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Entry}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Entry.Insts.CoreCloneClone : core.clone.Clone board.Entry := {
  clone := board.Entry.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::StructuralPartialEq for chain_prepared::board::Entry}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Entry.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.Entry := {
}

/-- [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Entry> for chain_prepared::board::Entry}::eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.Insts.CoreCmpPartialEqEntry.eq
  (self : board.Entry) (other : board.Entry) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | board.Entry.Post __self_0 __self_1 __self_2 __self_3 =>
      match other with
      | board.Entry.Post __arg1_0 __arg1_1 __arg1_2 __arg1_3 =>
        let b ← lift (core.cmp.impls.PartialEqU16.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqU16.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← board.Post.Insts.CoreCmpPartialEqPost.eq __self_2 __arg1_2
            if b2
            then
              bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_3
                __arg1_3
            else ok false
          else ok false
        else ok false
      | board.Entry.Heads _ _ _ _ _ => fail panic
      | board.Entry.Show _ _ _ _ _ => fail panic
      | board.Entry.Bundles _ _ _ _ => fail panic
      | board.Entry.Root _ _ _ => fail panic
    | board.Entry.Heads __self_0 __self_1 __self_2 __self_3 __self_4 =>
      match other with
      | board.Entry.Post _ _ _ _ => fail panic
      | board.Entry.Heads __arg1_0 __arg1_1 __arg1_2 __arg1_3 __arg1_4 =>
        let b ← lift (core.cmp.impls.PartialEqU16.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqU16.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← lift (core.cmp.impls.PartialEqU128.eq __self_2 __arg1_2)
            if b2
            then
              let b3 ← lift (core.cmp.impls.PartialEqU128.eq __self_3 __arg1_3)
              if b3
              then
                bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_4
                  __arg1_4
              else ok false
            else ok false
          else ok false
        else ok false
      | board.Entry.Show _ _ _ _ _ => fail panic
      | board.Entry.Bundles _ _ _ _ => fail panic
      | board.Entry.Root _ _ _ => fail panic
    | board.Entry.Show __self_0 __self_1 __self_2 __self_3 __self_4 =>
      match other with
      | board.Entry.Post _ _ _ _ => fail panic
      | board.Entry.Heads _ _ _ _ _ => fail panic
      | board.Entry.Show __arg1_0 __arg1_1 __arg1_2 __arg1_3 __arg1_4 =>
        let b ← lift (core.cmp.impls.PartialEqU16.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqU16.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← lift (core.cmp.impls.PartialEqU32.eq __self_2 __arg1_2)
            if b2
            then
              let b3 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                  __self_3 __arg1_3
              if b3
              then
                bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_4
                  __arg1_4
              else ok false
            else ok false
          else ok false
        else ok false
      | board.Entry.Bundles _ _ _ _ => fail panic
      | board.Entry.Root _ _ _ => fail panic
    | board.Entry.Bundles __self_0 __self_1 __self_2 __self_3 =>
      match other with
      | board.Entry.Post _ _ _ _ => fail panic
      | board.Entry.Heads _ _ _ _ _ => fail panic
      | board.Entry.Show _ _ _ _ _ => fail panic
      | board.Entry.Bundles __arg1_0 __arg1_1 __arg1_2 __arg1_3 =>
        let b ← lift (core.cmp.impls.PartialEqU16.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqU16.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← lift (core.cmp.impls.PartialEqU128.eq __self_2 __arg1_2)
            if b2
            then
              bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_3
                __arg1_3
            else ok false
          else ok false
        else ok false
      | board.Entry.Root _ _ _ => fail panic
    | board.Entry.Root __self_0 __self_1 __self_2 =>
      match other with
      | board.Entry.Post _ _ _ _ => fail panic
      | board.Entry.Heads _ _ _ _ _ => fail panic
      | board.Entry.Show _ _ _ _ _ => fail panic
      | board.Entry.Bundles _ _ _ _ => fail panic
      | board.Entry.Root __arg1_0 __arg1_1 __arg1_2 =>
        let b ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
            __arg1_0
        if b
        then
          let b1 ←
            bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
          if b1
          then
            bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_2 __arg1_2
          else ok false
        else ok false
  else ok false

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Entry> for chain_prepared::board::Entry}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Entry.Insts.CoreCmpPartialEqEntry : core.cmp.PartialEq
  board.Entry board.Entry := {
  eq := board.Entry.Insts.CoreCmpPartialEqEntry.eq
  ne := core.cmp.PartialEq.ne.trait_default
    board.Entry.Insts.CoreCmpPartialEqEntry
}

/-- [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Entry}::assert_fields_are_eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.Entry) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Entry}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Entry.Insts.CoreCmpEq : core.cmp.Eq board.Entry := {
  partialEqInst := board.Entry.Insts.CoreCmpPartialEqEntry
  assert_fields_are_eq := board.Entry.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_prepared::board::named]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.named
  (out : alloc.vec.Vec Std.U8) (kind : Std.U8) (round : Std.U16) (j : Std.U16)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let a ← lift (core.num.U16.to_be_bytes round)
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let a1 ← lift (core.num.U16.to_be_bytes j)
  let s1 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [chain_prepared::board::counted]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.counted_loop.body
  (bytes1 : Std.Usize) (rest : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if rest > 0#usize
  then
    let bytes2 ← bytes1 + 1#usize
    let rest1 ← rest >>> 7#i32
    ok (cont (bytes2, rest1))
  else ok (done bytes1)

/-- [chain_prepared::board::counted]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.counted_loop
  (bytes1 : Std.Usize) (rest : Std.Usize) : Result Std.Usize := do
  loop
    (fun (bytes2, rest1) => board.counted_loop.body bytes2 rest1)
    (bytes1, rest)

/-- [chain_prepared::board::counted]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.counted (len : Std.Usize) : Result Std.Usize := do
  let rest ← len >>> 7#i32
  let bytes1 ← board.counted_loop 1#usize rest
  bytes1 + len

/-- [chain_prepared::board::{chain_prepared::board::Entry}::place]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.place
  (self : board.Entry) :
  Result (Option (Std.U16 × board.Stage × Std.U16))
  := do
  match self with
  | board.Entry.Post round sender _ _ =>
    ok (some (round, board.Stage.Posts, sender))
  | board.Entry.Heads round reader _ _ _ =>
    ok (some (round, board.Stage.Heads, reader))
  | board.Entry.Show round sender _ _ _ =>
    ok (some (round, board.Stage.Shows, sender))
  | board.Entry.Bundles round reader _ _ =>
    ok (some (round, board.Stage.Bundles, reader))
  | board.Entry.Root _ _ _ => ok none

/-- [chain_prepared::board::{chain_prepared::board::Entry}::fields]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.fields
  (self : board.Entry) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match self with
  | board.Entry.Post round sender post _ =>
    let out1 ← board.named out 0#u8 round sender
    let out2 ← alloc.vec.Vec.push out1 post.step
    let a ← lift (core.num.U32.to_be_bytes post.size)
    let s ← lift (Array.to_slice a)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
    let s1 ← lift (Array.to_slice post.digest)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1
  | board.Entry.Heads round reader heads parts1 _ =>
    let out1 ← board.named out 1#u8 round reader
    let a ← lift (core.num.U128.to_le_bytes heads)
    let s ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    let a1 ← lift (core.num.U128.to_le_bytes parts1)
    let s1 ← lift (Array.to_slice a1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  | board.Entry.Show round sender size digest _ =>
    let out1 ← board.named out 2#u8 round sender
    let a ← lift (core.num.U32.to_be_bytes size)
    let s ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    let s1 ← lift (Array.to_slice digest)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  | board.Entry.Bundles round reader bundles _ =>
    let out1 ← board.named out 3#u8 round reader
    let a ← lift (core.num.U128.to_le_bytes bundles)
    let s ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  | board.Entry.Root root _ _ =>
    let out1 ← alloc.vec.Vec.push out 4#u8
    let s ← lift (Array.to_slice root)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [chain_prepared::board::{chain_prepared::board::Entry}::signature]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.signature (self : board.Entry) : Result bytes.bytes.Bytes := do
  match self with
  | board.Entry.Post _ _ _ signature => ok signature
  | board.Entry.Heads _ _ _ _ signature => ok signature
  | board.Entry.Show _ _ _ _ signature => ok signature
  | board.Entry.Bundles _ _ _ signature => ok signature
  | board.Entry.Root _ _ signature => ok signature

/-- [chain_prepared::board::{chain_prepared::board::Entry}::size]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.size (self : board.Entry) : Result Std.Usize := do
  let fields1 ←
    match self with
    | board.Entry.Post _ _ _ _ => 10#usize + varve.wire.DIGEST
    | board.Entry.Heads _ _ _ _ _ => ok 37#usize
    | board.Entry.Show _ _ _ _ _ => 9#usize + varve.wire.DIGEST
    | board.Entry.Bundles _ _ _ _ => ok 21#usize
    | board.Entry.Root _ cover _ =>
      do
      let i ← 1#usize + varve.wire.DIGEST
      let i1 ← bytes.bytes.Bytes.len cover
      let i2 ← board.counted i1
      i + i2
  let b ← board.Entry.signature self
  let i ← bytes.bytes.Bytes.len b
  let i1 ← board.counted i
  fields1 + i1

/-- [chain_prepared::board::{chain_prepared::board::Entry}::signed]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.signed
  (self : board.Entry) (setup : varve.setup.Setup) :
  Result (Option (Std.U16 × (alloc.vec.Vec Std.U8)))
  := do
  let o ← board.Entry.place self
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, _, j) := val
    let s ← lift (Array.to_slice setup.sid)
    let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let message1 ← board.Entry.fields self message
    ok (some (j, message1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.U16 × (alloc.vec.Vec Std.U8)) residual

/-- [chain_prepared::board::{chain_prepared::board::Entry}::sign]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.sign
  (self : board.Entry) (setup : varve.setup.Setup)
  (identity : varve.setup.Identity) (coins : Array Std.U8 32#usize) :
  Result (Option board.Entry)
  := do
  let o ← board.Entry.signed self setup
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, message) := val
    let s := alloc.vec.Vec.deref message
    let o1 ← varve.setup.Identity.sign identity board.CONTEXT s coins
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let signature ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from val1
      match self with
      | board.Entry.Post round sender post _ =>
        ok (some (board.Entry.Post round sender post signature))
      | board.Entry.Heads round reader heads parts1 _ =>
        ok (some (board.Entry.Heads round reader heads parts1 signature))
      | board.Entry.Show round sender size digest _ =>
        ok (some (board.Entry.Show round sender size digest signature))
      | board.Entry.Bundles round reader bundles _ =>
        ok (some (board.Entry.Bundles round reader bundles signature))
      | board.Entry.Root _ _ _ => ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        board.Entry residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      board.Entry residual

/-- [chain_prepared::board::{chain_prepared::board::Entry}::authentic]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Entry.authentic
  (self : board.Entry) (setup : varve.setup.Setup) : Result Bool := do
  let o ← board.Entry.signed self setup
  match o with
  | none => ok true
  | some p =>
    let (j, message) := p
    let s := alloc.vec.Vec.deref message
    let b ← board.Entry.signature self
    let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    varve.setup.Keyring.signed setup.keys j board.CONTEXT s s1

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Roots}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Roots.Insts.CoreCloneClone.clone
  (self : board.Roots) : Result board.Roots := do
  ok self

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Roots}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Roots.Insts.CoreCloneClone : core.clone.Clone board.Roots := {
  clone := board.Roots.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::Copy for chain_prepared::board::Roots}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Roots.Insts.CoreMarkerCopy : core.marker.Copy board.Roots := {
  cloneInst := board.Roots.Insts.CoreCloneClone
}

/-- [chain_prepared::board::{impl core::default::Default for chain_prepared::board::Roots}::default]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Roots.Insts.CoreDefaultDefault.default : Result board.Roots := do
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default (Array Std.U8 48#usize)
  let o1 ←
    core.option.Option.Insts.CoreDefaultDefault.default (Array Std.U8 48#usize)
  ok { table := o, size := (core.default.DefaultU32.default), keys := o1 }

/-- Trait implementation: [chain_prepared::board::{impl core::default::Default for chain_prepared::board::Roots}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Roots.Insts.CoreDefaultDefault : core.default.Default board.Roots
  := {
  default := board.Roots.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::StructuralPartialEq for chain_prepared::board::Roots}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Roots.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.Roots := {
}

/-- [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Roots> for chain_prepared::board::Roots}::eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Roots.Insts.CoreCmpPartialEqRoots.eq
  (self : board.Roots) (other : board.Roots) : Result Bool := do
  if self.size = other.size
  then
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8)
        self.table other.table
    if b
    then
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8)
        self.keys other.keys
    else ok false
  else ok false

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Roots> for chain_prepared::board::Roots}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Roots.Insts.CoreCmpPartialEqRoots : core.cmp.PartialEq
  board.Roots board.Roots := {
  eq := board.Roots.Insts.CoreCmpPartialEqRoots.eq
  ne := core.cmp.PartialEq.ne.trait_default
    board.Roots.Insts.CoreCmpPartialEqRoots
}

/-- [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Roots}::assert_fields_are_eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Roots.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.Roots) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Roots}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Roots.Insts.CoreCmpEq : core.cmp.Eq board.Roots := {
  partialEqInst := board.Roots.Insts.CoreCmpPartialEqRoots
  assert_fields_are_eq := board.Roots.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Record}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.Insts.CoreCloneClone.clone
  (self : board.Record) : Result board.Record := do
  let i ← lift (core.clone.impls.CloneU64.clone self.view)
  let i1 ← lift (core.clone.impls.CloneU64.clone self.parent)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.seeds
  let r ← board.Roots.Insts.CoreCloneClone.clone self.next
  let v1 ←
    alloc.vec.CloneVec.clone board.Entry.Insts.CoreCloneClone self.entries
  ok { view := i, parent := i1, seeds := v, next := r, entries := v1 }

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Record}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Record.Insts.CoreCloneClone : core.clone.Clone board.Record := {
  clone := board.Record.Insts.CoreCloneClone.clone
}

/-- [chain_prepared::board::{impl core::default::Default for chain_prepared::board::Record}::default]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.Insts.CoreDefaultDefault.default : Result board.Record := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Array Std.U8 32#usize)
  let r ← board.Roots.Insts.CoreDefaultDefault.default
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default board.Entry
  ok
    {
      view := (core.default.DefaultU64.default),
      parent := (core.default.DefaultU64.default),
      seeds := v,
      next := r,
      entries := v1
    }

/-- Trait implementation: [chain_prepared::board::{impl core::default::Default for chain_prepared::board::Record}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Record.Insts.CoreDefaultDefault : core.default.Default board.Record
  := {
  default := board.Record.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::StructuralPartialEq for chain_prepared::board::Record}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Record.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.Record := {
}

/-- [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Record> for chain_prepared::board::Record}::eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.Insts.CoreCmpPartialEqRecord.eq
  (self : board.Record) (other : board.Record) : Result Bool := do
  if self.view = other.view
  then
    if self.parent = other.parent
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq (Array.Insts.CoreCmpPartialEqArray
          32#usize core.cmp.PartialEqU8) self.seeds other.seeds
      if b
      then
        let b1 ←
          board.Roots.Insts.CoreCmpPartialEqRoots.eq self.next other.next
        if b1
        then
          alloc.vec.partial_eq.PartialEqVec.eq
            board.Entry.Insts.CoreCmpPartialEqEntry self.entries other.entries
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Record> for chain_prepared::board::Record}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Record.Insts.CoreCmpPartialEqRecord : core.cmp.PartialEq
  board.Record board.Record := {
  eq := board.Record.Insts.CoreCmpPartialEqRecord.eq
  ne := core.cmp.PartialEq.ne.trait_default
    board.Record.Insts.CoreCmpPartialEqRecord
}

/-- [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Record}::assert_fields_are_eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.Record) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Record}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Record.Insts.CoreCmpEq : core.cmp.Eq board.Record := {
  partialEqInst := board.Record.Insts.CoreCmpPartialEqRecord
  assert_fields_are_eq := board.Record.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_prepared::board::{chain_prepared::board::Record}::views]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Record.views_loop.body
  (iter : core.ops.range.Range Std.U64) (views : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done views)
  | some view =>
    let views1 ← alloc.vec.Vec.push views view
    ok (cont (iter1, views1))

/-- [chain_prepared::board::{chain_prepared::board::Record}::views]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Record.views_loop
  (iter : core.ops.range.Range Std.U64) (views : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, views1) => board.Record.views_loop.body iter1 views1)
    (iter, views)

/-- [chain_prepared::board::{chain_prepared::board::Record}::views]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.views
  (self : board.Record) : Result (alloc.vec.Vec Std.U64) := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ self.parent ] : Array
      Std.U64 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let next ← self.parent + 1#u64
  let oldest ← lift (core.num.U64.saturating_sub self.view board.SKIPPED)
  let i ← if next > oldest
          then ok next
          else ok oldest
  board.Record.views_loop { start := i, «end» := self.view } ret

/-- [chain_prepared::board::{chain_prepared::board::Record}::seeded]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Record.seeded_loop.body
  (plan : varve.setup.Plan) (views : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (seeded : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeded)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) views
        i
    let o1 ← varve.setup.Plan.row plan i1
    let b := core.option.Option.is_some o1
    if b
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          views i
      let seeded1 ← alloc.vec.Vec.push seeded i2
      ok (cont (iter1, seeded1))
    else ok (cont (iter1, seeded))

/-- [chain_prepared::board::{chain_prepared::board::Record}::seeded]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Record.seeded_loop
  (iter : core.ops.range.Range Std.Usize) (plan : varve.setup.Plan)
  (views : alloc.vec.Vec Std.U64) (seeded : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, seeded1) => board.Record.seeded_loop.body plan views iter1
      seeded1)
    (iter, seeded)

/-- [chain_prepared::board::{chain_prepared::board::Record}::seeded]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.seeded
  (self : board.Record) (plan : varve.setup.Plan) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let views ← board.Record.views self
  let i := alloc.vec.Vec.len views
  board.Record.seeded_loop { start := 0#usize, «end» := i } plan views
    (alloc.vec.Vec.new Std.U64)

/-- [chain_prepared::board::{chain_prepared::board::Record}::shows]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Record.shows
  (self : board.Record) (due : board.Record) : Result Bool := do
  if self.view = due.view
  then
    if self.parent = due.parent
    then
      alloc.vec.partial_eq.PartialEqVec.eq (Array.Insts.CoreCmpPartialEqArray
        32#usize core.cmp.PartialEqU8) self.seeds due.seeds
    else ok false
  else ok false

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Stage}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Stage.Insts.CoreCloneClone.clone
  (self : board.Stage) : Result board.Stage := do
  ok self

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Stage.Insts.CoreCloneClone : core.clone.Clone board.Stage := {
  clone := board.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::Copy for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Stage.Insts.CoreMarkerCopy : core.marker.Copy board.Stage := {
  cloneInst := board.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::StructuralPartialEq for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq board.Stage := {
}

/-- [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Stage> for chain_prepared::board::Stage}::eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : board.Stage) (other : board.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialEq<chain_prepared::board::Stage> for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq
  board.Stage board.Stage := {
  eq := board.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    board.Stage.Insts.CoreCmpPartialEqStage
}

/-- [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Stage}::assert_fields_are_eq]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : board.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Eq for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Stage.Insts.CoreCmpEq : core.cmp.Eq board.Stage := {
  partialEqInst := board.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := board.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_prepared::board::{impl core::cmp::Ord for chain_prepared::board::Stage}::cmp]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Stage.Insts.CoreCmpOrd.cmp
  (self : board.Stage) (other : board.Stage) : Result Ordering := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (core.cmp.impls.OrdIsize.cmp self1 other1)

/-- [chain_prepared::board::{impl core::cmp::PartialOrd<chain_prepared::board::Stage> for chain_prepared::board::Stage}::partial_cmp]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Stage.Insts.CoreCmpPartialOrdStage.partial_cmp
  (self : board.Stage) (other : board.Stage) : Result (Option Ordering) := do
  let o ← board.Stage.Insts.CoreCmpOrd.cmp self other
  ok (some o)

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::PartialOrd<chain_prepared::board::Stage> for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Stage.Insts.CoreCmpPartialOrdStage : core.cmp.PartialOrd board.Stage
  board.Stage := {
  partialEqInst := board.Stage.Insts.CoreCmpPartialEqStage
  partial_cmp := board.Stage.Insts.CoreCmpPartialOrdStage.partial_cmp
}

/-- Trait implementation: [chain_prepared::board::{impl core::cmp::Ord for chain_prepared::board::Stage}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
impl_def board.Stage.Insts.CoreCmpOrd : core.cmp.Ord board.Stage := {
  eqInst := board.Stage.Insts.CoreCmpEq
  partialOrdInst := board.Stage.Insts.CoreCmpPartialOrdStage
  cmp := board.Stage.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default board.Stage.Insts.CoreCmpOrd
}

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Test}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Test.Insts.CoreCloneClone.clone
  (self : board.Test) : Result board.Test := do
  ok self

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Test}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Test.Insts.CoreCloneClone : core.clone.Clone board.Test := {
  clone := board.Test.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_prepared::board::{impl core::marker::Copy for chain_prepared::board::Test}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Test.Insts.CoreMarkerCopy : core.marker.Copy board.Test := {
  cloneInst := board.Test.Insts.CoreCloneClone
}

/-- [chain_prepared::board::read]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.read
  («at» : Option board.Place) (sender : Std.U128) (reader : Std.U128)
  (heads : Std.U128) (lacks : Std.U128) :
  Result (Option board.Place)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch «at»
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (heads &&& sender)
    let at1 ←
      if i != 0#u128
      then do
           let i1 ← lift (val.heads ||| reader)
           ok { val with heads := i1 }
      else ok val
    let i1 ← lift (lacks &&& sender)
    if i1 != 0#u128
    then let i2 ← lift (at1.owed ||| reader)
         ok (some { at1 with owed := i2 })
    else ok (some at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      board.Place residual

/-- [chain_prepared::board::read_late]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.read_late
  («at» : Option board.Place) (sender : Std.U128) (reader : Std.U128)
  (bundles : Std.U128) :
  Result (Option board.Place)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch «at»
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (bundles &&& sender)
    if i != 0#u128
    then
      let i1 ← lift (val.bundles ||| reader)
      ok (some { val with bundles := i1 })
    else ok (some val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      board.Place residual

/-- [chain_prepared::board::among]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.among_loop.body
  (posts1 : Slice (Option board.Place)) (set : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option board.Place)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option board.Place))) (alloc.vec.Vec (Option board.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let i3 ← board.only i2
    let i4 ← lift (set &&& i3)
    if i4 != 0#u128
    then
      let o1 ← Slice.index_usize posts1 i
      let out1 ← alloc.vec.Vec.push out o1
      ok (cont (iter1, out1))
    else let out1 ← alloc.vec.Vec.push out none
         ok (cont (iter1, out1))

/-- [chain_prepared::board::among]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.among_loop
  (iter : core.ops.range.Range Std.Usize) (posts1 : Slice (Option board.Place))
  (set : Std.U128) (out : alloc.vec.Vec (Option board.Place)) :
  Result (alloc.vec.Vec (Option board.Place))
  := do
  loop
    (fun (iter1, out1) => board.among_loop.body posts1 set iter1 out1)
    (iter, out)

/-- [chain_prepared::board::among]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.among
  (posts1 : Slice (Option board.Place)) (set : Std.U128) :
  Result (alloc.vec.Vec (Option board.Place))
  := do
  let i := Slice.len posts1
  let out := alloc.vec.Vec.with_capacity (Option board.Place) i
  let i1 := Slice.len posts1
  board.among_loop { start := 0#usize, «end» := i1 } posts1 set out

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Session}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.Insts.CoreCloneClone.clone
  (self : board.Session) : Result board.Session := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.setup
  let i ← lift (core.clone.impls.CloneU16.clone self.round)
  let s ← board.Stage.Insts.CoreCloneClone.clone self.stage
  let i1 ← lift (core.clone.impls.CloneU64.clone self.since)
  let i2 ← lift (core.clone.impls.CloneU128.clone self.participants)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.steps
  let v1 ←
    alloc.vec.CloneVec.clone (core.option.Option.Insts.CoreCloneClone
      board.Place.Insts.CoreCloneClone) self.posts
  let i3 ← lift (core.clone.impls.CloneU128.clone self.readers)
  let i4 ← lift (core.clone.impls.CloneU16.clone self.named)
  let r ← board.Roots.Insts.CoreCloneClone.clone self.roots
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      (alloc.sync.Arc.Insts.CoreCloneClone (alloc.vec.Vec (Option board.Place))
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone) self.closed
  ok
    {
      setup := a,
      round := i,
      stage := s,
      since := i1,
      participants := i2,
      steps := v,
      posts := v1,
      readers := i3,
      named := i4,
      roots := r,
      closed := o
    }

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Session}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Session.Insts.CoreCloneClone : core.clone.Clone board.Session := {
  clone := board.Session.Insts.CoreCloneClone.clone
}

/-- [chain_prepared::board::{chain_prepared::board::Session}::open]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.open
  (setup : alloc.sync.Arc varve.setup.Setup) (height : Std.U64) :
  Result board.Session
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global setup
  let i ← 128#usize - s.n
  let i1 ← core.num.U128.MAX >>> i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 s.n
  let v1 ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      board.Place.Insts.CoreCloneClone) none s.n
  let r ← board.Roots.Insts.CoreDefaultDefault.default
  ok
    {
      setup,
      round := 1#u16,
      stage := board.Stage.Posts,
      since := height,
      participants := i1,
      steps := v,
      posts := v1,
      readers := 0#u128,
      named := 0#u16,
      roots := r,
      closed := none
    }

/-- [chain_prepared::board::{chain_prepared::board::Session}::done]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.done (self : board.Session) : Result Bool := do
  let b := core.option.Option.is_some self.roots.keys
  if b
  then ok true
  else
    let b1 := core.option.Option.is_some self.roots.table
    if b1
    then
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
      ok (s.plan.count = 0#usize)
    else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::listed]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.listed
  (self : board.Session) (j : Std.U16) : Result Bool := do
  if j >= 1#u16
  then
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    if i <= s.n
    then
      let i1 ← board.only j
      let i2 ← lift (self.participants &&& i1)
      ok (i2 != 0#u128)
    else ok false
  else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::post]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.post
  (self : board.Session) (j : Std.U16) : Result (Option board.Place) := do
  if j = 0#u16
  then ok none
  else
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 := alloc.vec.Vec.len self.posts
    if i > i1
    then ok none
    else
      let i2 ← lift (core.convert.num.FromUsizeU16.from j)
      let i3 ← i2 - 1#usize
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          board.Place)) self.posts i3
      core.option.Option.as_ref o

/-- [chain_prepared::board::{chain_prepared::board::Session}::held]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.held
  (self : board.Session) (readers : Std.U128) : Result Bool := do
  let i ← core.num.U128.count_ones readers
  let i1 ← lift (UScalar.cast .Usize i)
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  ok (i1 >= s.t)

/-- [chain_prepared::board::{chain_prepared::board::Session}::passes]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.passes
  (self : board.Session) (test : board.Test) («at» : board.Place) :
  Result Bool
  := do
  match test with
  | board.Test.Any => ok true
  | board.Test.Bound => board.bound «at».post.step
  | board.Test.Parted =>
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    let i ← board.max_part s «at».post.step
    ok (i > 0#usize)
  | board.Test.HeadLacks => let b ← board.Session.held self «at».heads
                            ok (¬ b)
  | board.Test.Stands =>
    let b ← board.Session.held self «at».heads
    if b
    then
      let i ← core.num.U128.count_ones «at».owed
      let i1 ← lift (UScalar.cast .Usize i)
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
      ok (i1 <= s.f)
    else ok false
  | board.Test.Owes => ok («at».owed != 0#u128)
  | board.Test.Unshown =>
    if «at».owed != 0#u128
    then ok (core.option.Option.is_none «at».show)
    else ok false
  | board.Test.Shown => ok (core.option.Option.is_some «at».show)
  | board.Test.BundleLacks =>
    let b := core.option.Option.is_some «at».show
    if b
    then let b1 ← board.Session.held self «at».bundles
         ok (¬ b1)
    else ok false
  | board.Test.Counts =>
    if «at».owed = 0#u128
    then ok true
    else board.Session.held self «at».bundles

/-- [chain_prepared::board::{chain_prepared::board::Session}::those]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Session.those_loop.body
  (a : alloc.sync.Arc varve.setup.Setup) (i : Std.U16) (s : board.Stage)
  (i1 : Std.U64) (i2 : Std.U128) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Option board.Place)) (i3 : Std.U128) (i4 : Std.U16)
  (r : board.Roots)
  (o : Option (alloc.sync.Arc (alloc.vec.Vec (Option board.Place))))
  (test : board.Test) (iter : core.ops.range.Range Std.Usize) (set : Std.U128)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done set)
  | some i5 =>
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        board.Place)) v1 i5
    match o2 with
    | none => ok (cont (iter1, set))
    | some «at» =>
      let b ←
        board.Session.passes
          {
            setup := a,
            round := i,
            stage := s,
            since := i1,
            participants := i2,
            steps := v,
            posts := v1,
            readers := i3,
            named := i4,
            roots := r,
            closed := o
          } test «at»
      if b
      then
        let i6 ← lift (UScalar.cast .U16 i5)
        let i7 ← i6 + 1#u16
        let i8 ← board.only i7
        let set1 ← lift (set ||| i8)
        ok (cont (iter1, set1))
      else ok (cont (iter1, set))

/-- [chain_prepared::board::{chain_prepared::board::Session}::those]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Session.those_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.sync.Arc varve.setup.Setup) (i : Std.U16) (s : board.Stage)
  (i1 : Std.U64) (i2 : Std.U128) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Option board.Place)) (i3 : Std.U128) (i4 : Std.U16)
  (r : board.Roots)
  (o : Option (alloc.sync.Arc (alloc.vec.Vec (Option board.Place))))
  (test : board.Test) (set : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, set1) => board.Session.those_loop.body a i s i1 i2 v v1 i3 i4
      r o test iter1 set1)
    (iter, set)

/-- [chain_prepared::board::{chain_prepared::board::Session}::those]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.those
  (self : board.Session) (test : board.Test) : Result Std.U128 := do
  let i := alloc.vec.Vec.len self.posts
  board.Session.those_loop { start := 0#usize, «end» := i } self.setup
    self.round self.stage self.since self.participants self.steps self.posts
    self.readers self.named self.roots self.closed test 0#u128

/-- [chain_prepared::board::{chain_prepared::board::Session}::bound]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.bound (self : board.Session) : Result Std.U128 := do
  let bound ← board.Session.those self board.Test.Bound
  let i ← core.num.U128.count_ones bound
  let i1 ← lift (UScalar.cast .Usize i)
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
  if i1 > s.f
  then ok bound
  else ok 0#u128

/-- [chain_prepared::board::{chain_prepared::board::Session}::follows]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.follows
  (self : board.Session) (round : Std.U16) (sender : Std.U16) (step : Std.U8) :
  Result Bool
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from sender)
  let i1 ← i - 1#usize
  let last ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.steps i1
  let i2 ← 17#isize + 0#isize
  let join ← lift (IScalar.hcast .U8 i2)
  let wide ← lift (core.convert.num.FromU16U8.from step)
  let b := core.option.Option.is_some self.roots.table
  if b
  then
    if step = join
    then ok true
    else
      if step > last
      then
        if step > join
        then
          let i3 ← 17#isize + 10#isize
          let i4 ← lift (IScalar.hcast .U8 i3)
          ok (step < i4)
        else ok false
      else ok false
  else
    let i3 ← 1#isize + 2#isize
    let i4 ← lift (IScalar.hcast .U16 i3)
    if round <= i4
    then ok (wide = round)
    else
      if step > last
      then
        let i5 ← 1#isize + 9#isize
        let i6 ← lift (IScalar.hcast .U8 i5)
        if step < i6
        then
          if wide >= round
          then let i7 ← wide - 2#u16
               ok (i7 <= round)
          else ok false
        else ok false
      else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::owes]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.owes
  (self : board.Session) (sender : Std.U16) (size : Std.U32) :
  Result Bool
  := do
  let o ← board.Session.post self sender
  match o with
  | none => ok false
  | some «at» =>
    let i ← core.num.U128.count_ones «at».owed
    let i1 ← lift (UScalar.cast .Usize i)
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    let i2 ← board.max_part s «at».post.step
    let i3 ← 4#usize + i2
    let most ← i1 * i3
    if «at».owed != 0#u128
    then
      let b := core.option.Option.is_none «at».show
      if b
      then let i4 ← lift (UScalar.cast .Usize size)
           ok (i4 <= most)
      else ok false
    else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::admits]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.admits
  (self : board.Session) (entry : board.Entry) : Result Bool := do
  let o ← board.Entry.place entry
  match o with
  | none =>
    let b ← board.Session.done self
    if b
    then ok false
    else
      match entry with
      | board.Entry.Post round sender post _ =>
        let o1 ← board.Session.post self sender
        let b1 := core.option.Option.is_none o1
        if b1
        then
          let b2 ← board.Session.follows self round sender post.step
          if b2
          then
            let i ← lift (UScalar.cast .Usize post.size)
            let s ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
            let i1 ← board.max_head s post.step
            ok (i <= i1)
          else ok false
        else ok false
      | board.Entry.Heads _ reader heads parts1 _ =>
        let i ← board.only reader
        let i1 ← lift (self.readers &&& i)
        if i1 = 0#u128
        then
          let i2 ← board.Session.those self board.Test.Any
          let i3 ← lift (~~~ i2)
          let i4 ← lift (heads &&& i3)
          if i4 = 0#u128
          then
            let i5 ← board.Session.bound self
            let i6 ← lift (heads &&& i5)
            let i7 ← lift (~~~ i6)
            let i8 ← lift (parts1 &&& i7)
            ok (i8 = 0#u128)
          else ok false
        else ok false
      | board.Entry.Show _ sender size _ _ =>
        board.Session.owes self sender size
      | board.Entry.Bundles _ reader bundles _ =>
        let i ← board.only reader
        let i1 ← lift (self.readers &&& i)
        if i1 = 0#u128
        then
          let i2 ← board.Session.those self board.Test.Shown
          let i3 ← lift (~~~ i2)
          let i4 ← lift (bundles &&& i3)
          ok (i4 = 0#u128)
        else ok false
      | board.Entry.Root root _ _ =>
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (Array.Insts.CoreCmpPartialEqArray 48#usize core.cmp.PartialEqU8))
          self.roots.table (some root)
  | some t =>
    let (round, stage, j) := t
    if round != self.round
    then ok false
    else
      let b ←
        core.cmp.PartialEq.ne.trait_default
          board.Stage.Insts.CoreCmpPartialEqStage stage self.stage
      if b
      then ok false
      else
        let b1 ← board.Session.listed self j
        if b1
        then
          let b2 ← board.Session.done self
          if b2
          then ok false
          else
            match entry with
            | board.Entry.Post round1 sender post _ =>
              let o1 ← board.Session.post self sender
              let b3 := core.option.Option.is_none o1
              if b3
              then
                let b4 ← board.Session.follows self round1 sender post.step
                if b4
                then
                  let i ← lift (UScalar.cast .Usize post.size)
                  let s ←
                    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                      self.setup
                  let i1 ← board.max_head s post.step
                  ok (i <= i1)
                else ok false
              else ok false
            | board.Entry.Heads _ reader heads parts1 _ =>
              let i ← board.only reader
              let i1 ← lift (self.readers &&& i)
              if i1 = 0#u128
              then
                let i2 ← board.Session.those self board.Test.Any
                let i3 ← lift (~~~ i2)
                let i4 ← lift (heads &&& i3)
                if i4 = 0#u128
                then
                  let i5 ← board.Session.bound self
                  let i6 ← lift (heads &&& i5)
                  let i7 ← lift (~~~ i6)
                  let i8 ← lift (parts1 &&& i7)
                  ok (i8 = 0#u128)
                else ok false
              else ok false
            | board.Entry.Show _ sender size _ _ =>
              board.Session.owes self sender size
            | board.Entry.Bundles _ reader bundles _ =>
              let i ← board.only reader
              let i1 ← lift (self.readers &&& i)
              if i1 = 0#u128
              then
                let i2 ← board.Session.those self board.Test.Shown
                let i3 ← lift (~~~ i2)
                let i4 ← lift (bundles &&& i3)
                ok (i4 = 0#u128)
              else ok false
            | board.Entry.Root root _ _ =>
              core.cmp.PartialEq.ne.trait_default
                (core.option.Option.Insts.CoreCmpPartialEqOption
                (Array.Insts.CoreCmpPartialEqArray 48#usize
                core.cmp.PartialEqU8)) self.roots.table (some root)
        else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::fits]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.fits
  (self : board.Session) (round : Std.U16) (j : Std.U16) (post : board.Post) :
  Result Bool
  := do
  let i ← 17#isize + 0#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  let (self1, joins) ←
    if post.step = i1
    then
      do
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
      let b : Bool ←
        if s.plan.count > 0#usize
        then
          do
          let i2 ← 1#isize + 6#isize
          let i3 ← lift (IScalar.hcast .U16 i2)
          ok (round > i3)
        else ok false
      ok (self, b)
    else ok (self, false)
  let b ←
    core.cmp.PartialEq.ne.trait_default board.Stage.Insts.CoreCmpPartialEqStage
      self1.stage board.Stage.Posts
  let posted : Bool ←
    if b
    then ok true
    else
      do
      let o ← board.Session.post self1 j
      ok (core.option.Option.is_some o)
  if joins
  then
    let i2 ← lift (UScalar.cast .Usize post.size)
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.setup
    let i3 ← board.max_head s post.step
    ok (i2 <= i3)
  else
    if posted
    then
      let b1 ← board.Session.follows self1 round j post.step
      if b1
      then
        let i2 ← lift (UScalar.cast .Usize post.size)
        let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.setup
        let i3 ← board.max_head s post.step
        ok (i2 <= i3)
      else ok false
    else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::ahead]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.ahead
  (self : board.Session) (entry : board.Entry) : Result Bool := do
  let o ← board.Entry.place entry
  match o with
  | none => ok false
  | some t =>
    let (round, stage, j) := t
    let later : Bool ←
      if round > self.round
      then ok true
      else
        if round = self.round
        then
          do
          let stage1 := read_discriminant stage
          let i ← lift (IScalar.hcast .U8 stage1)
          let i1 := read_discriminant self.stage
          let i2 ← lift (IScalar.hcast .U8 i1)
          ok (i > i2)
        else ok false
    if later
    then
      let i ← round - self.round
      if i > 1#u16
      then ok false
      else
        let b ← board.Session.listed self j
        if b
        then
          let b1 ← board.Session.done self
          if b1
          then ok false
          else
            match entry with
            | board.Entry.Post _ _ post _ =>
              board.Session.fits self round j post
            | board.Entry.Heads _ _ _ _ _ => ok true
            | board.Entry.Show _ _ _ _ _ => ok true
            | board.Entry.Bundles _ _ _ _ => ok true
            | board.Entry.Root _ _ _ => ok true
        else ok false
    else ok false

/-- [chain_prepared::board::{chain_prepared::board::Session}::awaits]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.awaits
  (self : board.Session) (entry : board.Entry) : Result Bool := do
  let b ← board.Session.ahead self entry
  if b
  then ok true
  else board.Session.admits self entry

/-- [chain_prepared::board::{chain_prepared::board::Session}::name]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.name
  (self : board.Session) (root : Array Std.U8 48#usize) (cover : Slice Std.U8)
  (proof : Slice Std.U8) :
  Result (Bool × board.Session)
  := do
  match self.roots.table with
  | none =>
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    let o ← posts.table_size s root cover
    match o with
    | none => ok (false, self)
    | some size =>
      let s1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
      let b ← varve.session.certified s1 root proof
      if b
      then
        let i ← lift (UScalar.cast .U32 size)
        let i1 ← lift (core.num.U16.saturating_add self.round 1#u16)
        ok (true,
          {
            self
              with
              named := i1,
              roots := { self.roots with table := (some root), size := i }
          })
      else ok (false, self)
  | some table =>
    let b ← core.slice.Slice.is_empty cover
    if b
    then
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
      let b1 ← varve_keys.batch.certified s table root proof
      if b1
      then
        ok (true,
          { self with roots := { self.roots with keys := (some root) } })
      else ok (false, self)
    else ok (false, self)

/-- [chain_prepared::board::{chain_prepared::board::Session}::heads]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Session.heads_loop.body
  (reader : Std.U16) (heads : Std.U128) (lacks : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option board.Place)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option board.Place))) (alloc.vec.Vec (Option board.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        board.Place)) v i
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let i3 ← board.only i2
    let i4 ← board.only reader
    let o2 ← board.read o1 i3 i4 heads lacks
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        board.Place)) v i
    let v1 := index_mut_back o2
    ok (cont (iter1, v1))

/-- [chain_prepared::board::{chain_prepared::board::Session}::heads]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Session.heads_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option board.Place)) (reader : Std.U16)
  (heads : Std.U128) (lacks : Std.U128) :
  Result (alloc.vec.Vec (Option board.Place))
  := do
  loop
    (fun (iter1, v1) => board.Session.heads_loop.body reader heads lacks iter1
      v1)
    (iter, v)

/-- [chain_prepared::board::{chain_prepared::board::Session}::heads]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.heads
  (self : board.Session) (reader : Std.U16) (heads : Std.U128)
  (parts1 : Std.U128) :
  Result board.Session
  := do
  let i ← board.Session.bound self
  let i1 ← lift (~~~ parts1)
  let lacks ← lift (i &&& i1)
  let i2 ← board.only reader
  let i3 ← lift (self.readers ||| i2)
  let i4 := alloc.vec.Vec.len self.posts
  let v ←
    board.Session.heads_loop { start := 0#usize, «end» := i4 } self.posts
      reader heads lacks
  ok { self with posts := v, readers := i3 }

/-- [chain_prepared::board::{chain_prepared::board::Session}::show]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.show
  (self : board.Session) (sender : Std.U16) (size : Std.U32)
  (digest : Array Std.U8 48#usize) :
  Result board.Session
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from sender)
  let i1 ← i - 1#usize
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      board.Place)) self.posts i1
  match o with
  | none => ok self
  | some «at» =>
    let i2 ← lift (core.convert.num.FromUsizeU16.from sender)
    let i3 ← i2 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        board.Place)) self.posts i3
    let v :=
      index_mut_back (some { «at» with «show» := (some (size, digest)) })
    ok { self with posts := v }

/-- [chain_prepared::board::{chain_prepared::board::Session}::bundles]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Session.bundles_loop.body
  (reader : Std.U16) (bundles : Std.U128)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option board.Place)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option board.Place))) (alloc.vec.Vec (Option board.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        board.Place)) v i
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let i3 ← board.only i2
    let i4 ← board.only reader
    let o2 ← board.read_late o1 i3 i4 bundles
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        board.Place)) v i
    let v1 := index_mut_back o2
    ok (cont (iter1, v1))

/-- [chain_prepared::board::{chain_prepared::board::Session}::bundles]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Session.bundles_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option board.Place)) (reader : Std.U16)
  (bundles : Std.U128) :
  Result (alloc.vec.Vec (Option board.Place))
  := do
  loop
    (fun (iter1, v1) => board.Session.bundles_loop.body reader bundles iter1
      v1)
    (iter, v)

/-- [chain_prepared::board::{chain_prepared::board::Session}::bundles]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.bundles
  (self : board.Session) (reader : Std.U16) (bundles : Std.U128) :
  Result board.Session
  := do
  let i ← board.only reader
  let i1 ← lift (self.readers ||| i)
  let i2 := alloc.vec.Vec.len self.posts
  let v ←
    board.Session.bundles_loop { start := 0#usize, «end» := i2 } self.posts
      reader bundles
  ok { self with posts := v, readers := i1 }

/-- [chain_prepared::board::{chain_prepared::board::Session}::next]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.next
  (self : board.Session) (height : Std.U64) : Result board.Session := do
  let i ← lift (core.num.U16.saturating_add self.round 1#u16)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.posts)
  let s1 ←
    core.slice.Slice.fill (core.option.Option.Insts.CoreCloneClone
      board.Place.Insts.CoreCloneClone) s none
  let v := deref_mut_back s1
  ok
    {
      self
        with
        round := i,
        stage := board.Stage.Posts,
        since := height,
        posts := v,
        readers := 0#u128
    }

/-- [chain_prepared::board::{chain_prepared::board::Session}::apply]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.apply
  (self : board.Session) (height : Std.U64) (entry : board.Entry) :
  Result (Bool × board.Session)
  := do
  let b ← board.Session.admits self entry
  if b
  then
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    let b1 ← board.Entry.authentic entry s
    if b1
    then
      match entry with
      | board.Entry.Post _ sender post _ =>
        let i ← lift (core.convert.num.FromUsizeU16.from sender)
        let i1 ← i - 1#usize
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option board.Place)) self.posts i1
        let i2 ← lift (core.convert.num.FromUsizeU16.from sender)
        let i3 ← i2 - 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U8) self.steps i3
        let v := index_mut_back1 post.step
        let v1 :=
          index_mut_back (some
            {
              post,
              heads := 0#u128,
              owed := 0#u128,
              «show» := none,
              bundles := 0#u128
            })
        ok (true, { self with steps := v, posts := v1 })
      | board.Entry.Heads _ reader heads parts1 _ =>
        let self1 ← board.Session.heads self reader heads parts1
        ok (true, self1)
      | board.Entry.Show _ sender size digest _ =>
        let self1 ← board.Session.show self sender size digest
        ok (true, self1)
      | board.Entry.Bundles _ reader bundles _ =>
        let self1 ← board.Session.bundles self reader bundles
        ok (true, self1)
      | board.Entry.Root root cover proof =>
        let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref cover
        let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref proof
        let (b2, self1) ← board.Session.name self root s1 s2
        if b2
        then let self2 ← board.Session.next self1 height
             ok (true, self2)
        else ok (false, self1)
    else ok (false, self)
  else ok (false, self)

/-- [chain_prepared::board::{chain_prepared::board::Session}::take]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Session.take_loop.body
  (height : Std.U64) (pool : Slice board.Entry) (roots : Bool)
  (room : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : board.Session) (taken : alloc.vec.Vec board.Entry) (used : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × board.Session ×
    (alloc.vec.Vec board.Entry) × Std.Usize) (Std.Usize × board.Session ×
    (alloc.vec.Vec board.Entry)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (used, self, taken))
  | some i =>
    let e ← Slice.index_usize pool i
    let o1 ← board.Entry.place e
    let b := core.option.Option.is_none o1
    if b = roots
    then
      let e1 ← Slice.index_usize pool i
      let size ← board.Entry.size e1
      let i1 := alloc.vec.Vec.len taken
      if i1 < board.ENTRIES
      then
        if used = 0#usize
        then
          let e2 ← Slice.index_usize pool i
          let (b1, self1) ← board.Session.apply self height e2
          if b1
          then
            let used1 ← used + size
            let e3 ← Slice.index_usize pool i
            let e4 ← board.Entry.Insts.CoreCloneClone.clone e3
            let taken1 ← alloc.vec.Vec.push taken e4
            ok (cont (iter1, self1, taken1, used1))
          else ok (cont (iter1, self1, taken, used))
        else
          let i2 ← used + size
          if i2 <= room
          then
            let e2 ← Slice.index_usize pool i
            let (b1, self1) ← board.Session.apply self height e2
            if b1
            then
              let used1 ← used + size
              let e3 ← Slice.index_usize pool i
              let e4 ← board.Entry.Insts.CoreCloneClone.clone e3
              let taken1 ← alloc.vec.Vec.push taken e4
              ok (cont (iter1, self1, taken1, used1))
            else ok (cont (iter1, self1, taken, used))
          else ok (cont (iter1, self, taken, used))
      else ok (cont (iter1, self, taken, used))
    else ok (cont (iter1, self, taken, used))

/-- [chain_prepared::board::{chain_prepared::board::Session}::take]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Session.take_loop
  (iter : core.ops.range.Range Std.Usize) (self : board.Session)
  (height : Std.U64) (pool : Slice board.Entry) (roots : Bool)
  (room : Std.Usize) (taken : alloc.vec.Vec board.Entry) (used : Std.Usize) :
  Result (Std.Usize × board.Session × (alloc.vec.Vec board.Entry))
  := do
  loop
    (fun (iter1, self1, taken1, used1) => board.Session.take_loop.body height
      pool roots room iter1 self1 taken1 used1)
    (iter, self, taken, used)

/-- [chain_prepared::board::{chain_prepared::board::Session}::take]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.take
  (self : board.Session) (height : Std.U64) (pool : Slice board.Entry)
  (roots : Bool) (room : Std.Usize) (taken : alloc.vec.Vec board.Entry)
  (used : Std.Usize) :
  Result (Std.Usize × board.Session × (alloc.vec.Vec board.Entry))
  := do
  let i := Slice.len pool
  board.Session.take_loop { start := 0#usize, «end» := i } self height pool
    roots room taken used

/-- [chain_prepared::board::{chain_prepared::board::Session}::fill]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.fill
  (self : board.Session) (height : Std.U64) (pool : Slice board.Entry)
  (room : Std.Usize) :
  Result (alloc.vec.Vec board.Entry)
  := do
  let (used, self1, taken) ←
    board.Session.take self height pool true room (alloc.vec.Vec.new
      board.Entry) 0#usize
  let (_, _, taken1) ←
    board.Session.take self1 height pool false room taken used
  ok taken1

/-- [chain_prepared::board::{chain_prepared::board::Session}::ends]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.ends (self : board.Session) (late : Bool) : Result Bool := do
  let senders ← board.Session.those self board.Test.Any
  let i ← lift (~~~ self.readers)
  let i1 ← lift (senders &&& i)
  match self.stage with
  | board.Stage.Posts =>
    let b ← board.Session.held self senders
    if b
    then if late
         then ok true
         else ok (senders = self.participants)
    else ok false
  | board.Stage.Heads =>
    let i2 ← board.Session.those self board.Test.Parted
    let i3 ← core.num.U128.count_ones i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.setup
    if late
    then ok true
    else
      if i1 = 0#u128
      then ok true
      else
        if i4 <= s.f
        then
          let i5 ← board.Session.those self board.Test.HeadLacks
          ok (i5 = 0#u128)
        else ok false
  | board.Stage.Shows =>
    if late
    then ok true
    else let i2 ← board.Session.those self board.Test.Unshown
         ok (i2 = 0#u128)
  | board.Stage.Bundles =>
    if late
    then ok true
    else
      if i1 = 0#u128
      then ok true
      else
        let i2 ← board.Session.those self board.Test.BundleLacks
        ok (i2 = 0#u128)

/-- [chain_prepared::board::{chain_prepared::board::Session}::settle]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.settle
  (self : board.Session) (late : Bool) :
  Result (board.Next × board.Session)
  := do
  let b ← board.Session.ends self late
  if b
  then
    match self.stage with
    | board.Stage.Posts => ok (board.Next.Enter board.Stage.Heads, self)
    | board.Stage.Heads =>
      let s := alloc.vec.Vec.deref self.posts
      let i ← board.Session.those self board.Test.Stands
      let v ← board.among s i
      let i1 ← board.Session.those { self with posts := v } board.Test.Owes
      if i1 != 0#u128
      then ok (board.Next.Enter board.Stage.Shows, { self with posts := v })
      else ok (board.Next.Close, { self with posts := v })
    | board.Stage.Shows =>
      let i ← board.Session.those self board.Test.Shown
      if i != 0#u128
      then ok (board.Next.Enter board.Stage.Bundles, self)
      else ok (board.Next.Close, self)
    | board.Stage.Bundles => ok (board.Next.Close, self)
  else ok (board.Next.Wait, self)

/-- [chain_prepared::board::{chain_prepared::board::Session}::advance]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.advance
  (self : board.Session) (window : Std.U64) (height : Std.U64) :
  Result board.Session
  := do
  let i ← self.since + window
  let (n, self1) ← board.Session.settle self (height >= i)
  match n with
  | board.Next.Wait => ok self1
  | board.Next.Enter stage =>
    ok { self1 with stage, since := height, readers := 0#u128 }
  | board.Next.Close =>
    let count ← board.Session.those self1 board.Test.Counts
    let s := alloc.vec.Vec.deref self1.posts
    let v ← board.among s count
    let a ← alloc.sync.Arc.new v
    let i1 ← if self1.round = 1#u16
             then ok count
             else ok self1.participants
    board.Session.next { self1 with participants := i1, closed := (some a) }
      height

/-- [chain_prepared::board::{chain_prepared::board::Session}::block]: loop body 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.board.Session.block_loop.body
  (height : Std.U64) (entries : Slice board.Entry)
  (iter : core.ops.range.Range Std.Usize) (next : board.Session) (valid : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × board.Session × Bool)
    (board.Session × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (next, valid))
  | some i =>
    if valid
    then
      let e ← Slice.index_usize entries i
      let (valid1, next1) ← board.Session.apply next height e
      ok (cont (iter1, next1, valid1))
    else ok (cont (iter1, next, false))

/-- [chain_prepared::board::{chain_prepared::board::Session}::block]: loop 0:
    Source: 'prepared/src/board.rs' -/
@[rust_loop]
def _root_.chain_prepared.board.Session.block_loop
  (iter : core.ops.range.Range Std.Usize) (height : Std.U64)
  (entries : Slice board.Entry) (next : board.Session) (valid : Bool) :
  Result (board.Session × Bool)
  := do
  loop
    (fun (iter1, next1, valid1) => board.Session.block_loop.body height entries
      iter1 next1 valid1)
    (iter, next, valid)

/-- [chain_prepared::board::{chain_prepared::board::Session}::block]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Session.block
  (self : board.Session) (window : Std.U64) (height : Std.U64)
  (entries : Slice board.Entry) :
  Result (Option board.Session)
  := do
  let next ← board.Session.Insts.CoreCloneClone.clone self
  let i := Slice.len entries
  let (next1, valid) ←
    board.Session.block_loop { start := 0#usize, «end» := i } height entries
      { next with closed := none } true
  if valid
  then let next2 ← board.Session.advance next1 window height
       ok (some next2)
  else ok none

/-- [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Board}::clone]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Board.Insts.CoreCloneClone.clone
  (self : board.Board) : Result board.Board := do
  let r ← board.Roots.Insts.CoreCloneClone.clone self.running
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      board.Session.Insts.CoreCloneClone self.session
  ok { running := r, session := o }

/-- Trait implementation: [chain_prepared::board::{impl core::clone::Clone for chain_prepared::board::Board}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Board.Insts.CoreCloneClone : core.clone.Clone board.Board := {
  clone := board.Board.Insts.CoreCloneClone.clone
}

/-- [chain_prepared::board::{impl core::default::Default for chain_prepared::board::Board}::default]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Board.Insts.CoreDefaultDefault.default : Result board.Board := do
  let r ← board.Roots.Insts.CoreDefaultDefault.default
  let o ← core.option.Option.Insts.CoreDefaultDefault.default board.Session
  ok { running := r, session := o }

/-- Trait implementation: [chain_prepared::board::{impl core::default::Default for chain_prepared::board::Board}]
    Source: 'prepared/src/board.rs' -/
@[reducible]
def _root_.chain_prepared.board.Board.Insts.CoreDefaultDefault : core.default.Default board.Board
  := {
  default := board.Board.Insts.CoreDefaultDefault.default
}

/-- [chain_prepared::board::{chain_prepared::board::Board}::next]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Board.next (self : board.Board) : Result board.Roots := do
  match self.session with
  | none => board.Roots.Insts.CoreDefaultDefault.default
  | some session => ok session.roots

/-- [chain_prepared::board::{chain_prepared::board::Board}::step]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.Board.step
  (self : board.Board) (window : Std.U64) (height : Std.U64) (last : Bool)
  (opens : Option (alloc.sync.Arc varve.setup.Setup)) (record : board.Record) :
  Result (Option board.Board)
  := do
  if last
  then
    let b ← alloc.vec.Vec.is_empty Global record.entries
    let valid : Bool ←
      if b
      then
        do
        let r ← board.Board.next self
        board.Roots.Insts.CoreCmpPartialEqRoots.eq record.next r
      else ok false
    core.bool.Bool.then_some valid ({ running := record.next, session := none }
      : board.Board)
  else
    match self.session with
    | none =>
      let b ← alloc.vec.Vec.is_empty Global record.entries
      if b
      then
        let session ←
          match opens with
          | none => ok none
          | some setup =>
            do
            let s ← board.Session.open setup height
            ok (some s)
        let r ← board.Roots.Insts.CoreDefaultDefault.default
        let b1 ← board.Roots.Insts.CoreCmpPartialEqRoots.eq record.next r
        core.bool.Bool.then_some b1 { self with session }
      else ok none
    | some session =>
      let s := alloc.vec.Vec.deref record.entries
      let o ← board.Session.block session window height s
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          match opens with
          | none => ok val
          | some setup => board.Session.open setup height
        let r ← board.Roots.Insts.CoreDefaultDefault.default
        let b ← board.Roots.Insts.CoreCmpPartialEqRoots.eq record.next r
        core.bool.Bool.then_some b { self with session := (some s1) }
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          board.Board residual

/-- [chain_prepared::board::max_entry]:
    Source: 'prepared/src/board.rs' -/
def _root_.chain_prepared.board.max_entry (n : Std.Usize) : Result Std.Usize := do
  let i ← 16#usize + varve.wire.DIGEST
  let i1 ← board.COVER
  let i2 ← i + i1
  let i3 ← chain_core.committee.quorum n
  let i4 ← 1#usize + varve.wire.SIGNATURE
  let i5 ← i3 * i4
  i2 + i5

end chain_prepared
