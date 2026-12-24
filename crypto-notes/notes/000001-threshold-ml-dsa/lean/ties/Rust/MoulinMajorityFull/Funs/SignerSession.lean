-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Coordinator
import Rust.MoulinMajorityFull.Funs.CoordinatorRelay
import Rust.MoulinMajorityFull.Funs.CoordinatorRound
import Rust.MoulinMajorityFull.Funs.Error
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.SignerValues
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.Error
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.SignerSession
import Rust.MoulinMajorityFull.Types.SignerValues
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signer::session::{impl core::clone::Clone for moulin_majority_full::signer::session::Party}::clone]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCloneClone.clone
  (self : signer.session.Party) : Result signer.session.Party := do
  ok self

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::clone::Clone for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCloneClone : core.clone.Clone
  signer.session.Party := {
  clone := signer.session.Party.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::marker::Copy for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreMarkerCopy : core.marker.Copy
  signer.session.Party := {
  cloneInst := signer.session.Party.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::marker::StructuralPartialEq for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq signer.session.Party := {
}

/-- [moulin_majority_full::signer::session::{impl core::cmp::PartialEq<moulin_majority_full::signer::session::Party> for moulin_majority_full::signer::session::Party}::eq]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCmpPartialEqParty.eq
  (self : signer.session.Party) (other : signer.session.Party) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | signer.session.Party.Old __self_0 =>
      match other with
      | signer.session.Party.Old __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | signer.session.Party.New _ => fail panic
    | signer.session.Party.New __self_0 =>
      match other with
      | signer.session.Party.Old _ => fail panic
      | signer.session.Party.New __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::cmp::PartialEq<moulin_majority_full::signer::session::Party> for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
impl_def signer.session.Party.Insts.CoreCmpPartialEqParty : core.cmp.PartialEq
  signer.session.Party signer.session.Party := {
  eq := signer.session.Party.Insts.CoreCmpPartialEqParty.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.session.Party.Insts.CoreCmpPartialEqParty
}

/-- [moulin_majority_full::signer::session::{impl core::cmp::Eq for moulin_majority_full::signer::session::Party}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCmpEq.assert_fields_are_eq
  (self : signer.session.Party) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::cmp::Eq for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCmpEq : core.cmp.Eq signer.session.Party
  := {
  partialEqInst := signer.session.Party.Insts.CoreCmpPartialEqParty
  assert_fields_are_eq :=
    signer.session.Party.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::signer::session::{impl core::cmp::Ord for moulin_majority_full::signer::session::Party}::cmp]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCmpOrd.cmp
  (self : signer.session.Party) (other : signer.session.Party) :
  Result Ordering
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  let o ← lift (core.cmp.impls.OrdIsize.cmp self1 other1)
  match o with
  | Ordering.lt => ok Ordering.lt
  | Ordering.eq =>
    match self with
    | signer.session.Party.Old __self_0 =>
      match other with
      | signer.session.Party.Old __arg1_0 =>
        ok (core.cmp.impls.OrdU8.cmp __self_0 __arg1_0)
      | signer.session.Party.New _ => fail panic
    | signer.session.Party.New __self_0 =>
      match other with
      | signer.session.Party.Old _ => fail panic
      | signer.session.Party.New __arg1_0 =>
        ok (core.cmp.impls.OrdU8.cmp __self_0 __arg1_0)
  | Ordering.gt => ok Ordering.gt

/-- [moulin_majority_full::signer::session::{impl core::cmp::PartialOrd<moulin_majority_full::signer::session::Party> for moulin_majority_full::signer::session::Party}::partial_cmp]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Party.Insts.CoreCmpPartialOrdParty.partial_cmp
  (self : signer.session.Party) (other : signer.session.Party) :
  Result (Option Ordering)
  := do
  let o ← signer.session.Party.Insts.CoreCmpOrd.cmp self other
  ok (some o)

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::cmp::PartialOrd<moulin_majority_full::signer::session::Party> for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
impl_def signer.session.Party.Insts.CoreCmpPartialOrdParty :
  core.cmp.PartialOrd signer.session.Party signer.session.Party := {
  partialEqInst := signer.session.Party.Insts.CoreCmpPartialEqParty
  partial_cmp := signer.session.Party.Insts.CoreCmpPartialOrdParty.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default
    signer.session.Party.Insts.CoreCmpPartialOrdParty
}

/-- Trait implementation: [moulin_majority_full::signer::session::{impl core::cmp::Ord for moulin_majority_full::signer::session::Party}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
impl_def signer.session.Party.Insts.CoreCmpOrd : core.cmp.Ord
  signer.session.Party := {
  eqInst := signer.session.Party.Insts.CoreCmpEq
  partialOrdInst := signer.session.Party.Insts.CoreCmpPartialOrdParty
  cmp := signer.session.Party.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default signer.session.Party.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default signer.session.Party.Insts.CoreCmpOrd
}

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for [u8; 64usize]}::of]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome.of
  (t : coordinator.Turn) (coordinator1 : Option coordinator.Coordinator)
  (s : Slice signer.session.Party) :
  Result ((core.result.Result (Array Std.U8 64#usize) error.Error) × (Option
    coordinator.Coordinator))
  := do
  match coordinator1 with
  | none => ok (core.result.Result.Err error.Error.NoSuchRun, none)
  | some coordinator2 =>
    let o ← coordinator.Coordinator.impl.name coordinator2
    let r ← core.option.Option.ok_or o error.Error.NoSuchRun
    ok (r, coordinator1)

/-- Trait implementation: [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for [u8; 64usize]}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome :
  signer.session.Outcome (Array Std.U8 64#usize) := {
  of := ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome.of
}

/-- [moulin_majority_full::signer::session::old_index]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.old_index
  (party : signer.session.Party) : Result Std.U8 := do
  match party with
  | signer.session.Party.Old index => ok index
  | signer.session.Party.New _ => ok 0#u8

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for moulin_majority_full::signer::session::ReadyBatch}::of]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body
  (places : Slice signer.session.Party) (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some place =>
    let p ← Slice.index_usize places place
    let i ← signer.session.old_index p
    let parties1 ← alloc.vec.Vec.push parties i
    ok (cont (iter1, parties1))

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for moulin_majority_full::signer::session::ReadyBatch}::of]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop
  (iter : core.ops.range.Range Std.Usize) (places : Slice signer.session.Party)
  (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) =>
      signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body
      places iter1 parties1)
    (iter, parties)

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for moulin_majority_full::signer::session::ReadyBatch}::of]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of
  (t : coordinator.Turn) (coordinator1 : Option coordinator.Coordinator)
  (places : Slice signer.session.Party) :
  Result ((core.result.Result signer.session.ReadyBatch error.Error) × (Option
    coordinator.Coordinator))
  := do
  let (o, coordinator2) := core.option.Option.take coordinator1
  let r ← core.option.Option.ok_or o error.Error.NoSuchRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let q ← coordinator.Coordinator.impl.quorum val
    let i ← quorum.Quorum.len q
    let parties ←
      signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop
        { start := 0#usize, «end» := i } places (alloc.vec.Vec.new Std.U8)
    ok (core.result.Result.Ok { coordinator := val, parties }, coordinator2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.session.ReadyBatch (core.convert.FromSame error.Error) residual
    ok (r1, coordinator2)

/-- Trait implementation: [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for moulin_majority_full::signer::session::ReadyBatch}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome :
  signer.session.Outcome signer.session.ReadyBatch := {
  of :=
    signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome.of
}

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for alloc::vec::Vec<moulin_majority_full::signer::values::Signature>}::of]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (signed : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (signatures : alloc.vec.Vec signer.values.Signature) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec signer.values.Signature))
    (alloc.vec.Vec signer.values.Signature))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signatures)
  | some k =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) signed k
    let (v1, v2) := core.mem.replace v (alloc.vec.Vec.new Std.U8)
    let signatures1 ← alloc.vec.Vec.push signatures v1
    let signed1 := index_mut_back v2
    ok (cont (iter1, signed1, signatures1))

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for alloc::vec::Vec<moulin_majority_full::signer::values::Signature>}::of]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop
  (iter : core.ops.range.Range Std.Usize)
  (signed : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (signatures : alloc.vec.Vec signer.values.Signature) :
  Result (alloc.vec.Vec signer.values.Signature)
  := do
  loop
    (fun (iter1, signed1, signatures1) =>
      alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop.body
      iter1 signed1 signatures1)
    (iter, signed, signatures)

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for alloc::vec::Vec<moulin_majority_full::signer::values::Signature>}::of]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of
  (turn : coordinator.Turn) (o : Option coordinator.Coordinator)
  (s : Slice signer.session.Party) :
  Result ((core.result.Result (alloc.vec.Vec signer.values.Signature)
    error.Error) × (Option coordinator.Coordinator))
  := do
  match turn with
  | coordinator.Turn.Round =>
    ok (core.result.Result.Err error.Error.NoSuchRun, o)
  | coordinator.Turn.Stored =>
    ok (core.result.Result.Err error.Error.NoSuchRun, o)
  | coordinator.Turn.Ready =>
    ok (core.result.Result.Err error.Error.NoSuchRun, o)
  | coordinator.Turn.Signed signed =>
    let i := alloc.vec.Vec.len signed
    let signatures ←
      alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of_loop
        { start := 0#usize, «end» := i } signed (alloc.vec.Vec.new
        signer.values.Signature)
    ok (core.result.Result.Ok signatures, o)

/-- [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for core::option::Option<moulin_majority_full::signer::values::Signature>}::of]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.core.option.OptionSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of
  (turn : coordinator.Turn) (coordinator1 : Option coordinator.Coordinator)
  (places : Slice signer.session.Party) :
  Result ((core.result.Result (Option signer.values.Signature) error.Error) ×
    (Option coordinator.Coordinator))
  := do
  let (r, coordinator2) ←
    alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of
      turn coordinator1 places
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val
    if b
    then ok (core.result.Result.Ok none, coordinator2)
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          signer.values.Signature) val 0#usize
      let s1 ← signer.values.Signature.Insts.CoreCloneClone.clone s
      ok (core.result.Result.Ok (some s1), coordinator2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option signer.values.Signature) (core.convert.FromSame error.Error)
        residual
    ok (r1, coordinator2)

/-- Trait implementation: [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for core::option::Option<moulin_majority_full::signer::values::Signature>}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.core.option.OptionSignature.Insts.Moulin_majority_fullSignerSessionOutcome
  : signer.session.Outcome (Option signer.values.Signature) := {
  of :=
    core.option.OptionSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of
}

/-- Trait implementation: [moulin_majority_full::signer::session::{impl moulin_majority_full::signer::session::Outcome for alloc::vec::Vec<moulin_majority_full::signer::values::Signature>}]
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[reducible]
def _root_.moulin_majority_full.alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome :
  signer.session.Outcome (alloc.vec.Vec signer.values.Signature) := {
  of :=
    alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome.of
}

/-- [moulin_majority_full::signer::session::old]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.old_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec signer.session.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    signer.session.Party)) (alloc.vec.Vec signer.session.Party))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some k =>
    let i ← Slice.index_usize parties k
    let places1 ← alloc.vec.Vec.push places (signer.session.Party.Old i)
    ok (cont (iter1, places1))

/-- [moulin_majority_full::signer::session::old]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.old_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (places : alloc.vec.Vec signer.session.Party) :
  Result (alloc.vec.Vec signer.session.Party)
  := do
  loop
    (fun (iter1, places1) => signer.session.old_loop.body parties iter1
      places1)
    (iter, places)

/-- [moulin_majority_full::signer::session::old]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.old
  (parties : Slice Std.U8) : Result (alloc.vec.Vec signer.session.Party) := do
  let i := Slice.len parties
  signer.session.old_loop { start := 0#usize, «end» := i } parties
    (alloc.vec.Vec.new signer.session.Party)

/-- [moulin_majority_full::signer::session::enough]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.enough_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k =>
    let i ← k - 1#usize
    let i1 ← Slice.index_usize parties i
    let i2 ← Slice.index_usize parties k
    if i1 >= i2
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::signer::session::enough]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.enough_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => signer.session.enough_loop.body parties iter1)
    iter

/-- [moulin_majority_full::signer::session::enough]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.enough
  (committee : signer.values.Committee) (parties : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len parties
  let i1 ← quorum.least_set committee
  if i < i1
  then ok false
  else
    let b ← key_share.Committee.holds committee parties
    if b
    then
      let i2 := Slice.len parties
      signer.session.enough_loop { start := 1#usize, «end» := i2 } parties
    else ok false

/-- [moulin_majority_full::signer::session::place_of]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.place_of_loop.body
  (places : Slice signer.session.Party) (party : signer.session.Party)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    Std.Usize error.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Err error.Error.NoSuchRun))
  | some place =>
    let p ← Slice.index_usize places place
    let b ← signer.session.Party.Insts.CoreCmpPartialEqParty.eq p party
    if b
    then ok (done (core.result.Result.Ok place))
    else ok (cont iter1)

/-- [moulin_majority_full::signer::session::place_of]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (places : Slice signer.session.Party)
  (party : signer.session.Party) :
  Result (core.result.Result Std.Usize error.Error)
  := do
  loop
    (fun iter1 => signer.session.place_of_loop.body places party iter1)
    iter

/-- [moulin_majority_full::signer::session::place_of]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.place_of
  (places : Slice signer.session.Party) (party : signer.session.Party) :
  Result (core.result.Result Std.Usize error.Error)
  := do
  let i := Slice.len places
  signer.session.place_of_loop { start := 0#usize, «end» := i } places party

/-- [moulin_majority_full::signer::session::parties_at]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.parties_at_loop.body
  (places : Slice signer.session.Party) (chosen : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec signer.session.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    signer.session.Party)) (alloc.vec.Vec signer.session.Party))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some k =>
    let i ← Slice.index_usize chosen k
    let p ← Slice.index_usize places i
    let parties1 ← alloc.vec.Vec.push parties p
    ok (cont (iter1, parties1))

/-- [moulin_majority_full::signer::session::parties_at]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.parties_at_loop
  (iter : core.ops.range.Range Std.Usize) (places : Slice signer.session.Party)
  (chosen : Slice Std.Usize) (parties : alloc.vec.Vec signer.session.Party) :
  Result (alloc.vec.Vec signer.session.Party)
  := do
  loop
    (fun (iter1, parties1) => signer.session.parties_at_loop.body places chosen
      iter1 parties1)
    (iter, parties)

/-- [moulin_majority_full::signer::session::parties_at]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.parties_at
  (places : Slice signer.session.Party) (chosen : Slice Std.Usize) :
  Result (alloc.vec.Vec signer.session.Party)
  := do
  let i := Slice.len chosen
  signer.session.parties_at_loop { start := 0#usize, «end» := i } places chosen
    (alloc.vec.Vec.new signer.session.Party)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::open]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.open
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (coordinator1 : coordinator.Coordinator)
  (places : alloc.vec.Vec signer.session.Party) :
  Result (core.result.Result (signer.session.Session Out) error.Error)
  := do
  let (r, coordinator2) ← coordinator.Coordinator.turn coordinator1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok
      { coordinator := (some coordinator2), places, out := () })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (signer.session.Session Out) error.Error.Insts.CoreConvertFromEnd
      residual

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<[u8; 64usize]>}::key_generation]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.SessionArrayU864.key_generation
  (committee : signer.values.Committee) :
  Result (core.result.Result ((signer.session.Session (Array Std.U8 64#usize))
    × signer.values.Task) error.Error)
  := do
  let s ← signer.values.Committee.as_bytes committee
  let o ← coordinator.Coordinator.key_generation s
  let r ← core.option.Option.ok_or o error.Error.BadCommittee
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (coordinator1, task1) := val
    let q ← coordinator.Coordinator.impl.quorum coordinator1
    let s1 := alloc.vec.Vec.deref q.old
    let places ← signer.session.old s1
    let r1 ←
      signer.session.Session.open
        ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome coordinator1
        places
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val1, task1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((signer.session.Session (Array Std.U8 64#usize)) × signer.values.Task)
        (core.convert.FromSame error.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((signer.session.Session (Array Std.U8 64#usize)) × signer.values.Task)
      (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<moulin_majority_full::signer::session::ReadyBatch>}::packed_on]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.SessionReadyBatch.packed_on
  (key1 : signer.values.Reported) (parties : Slice Std.U8) (attempts : Std.U8)
  (part : Array Std.U8 2#usize) (fresh : Array (Array Std.U8 64#usize) 2#usize)
  :
  Result (core.result.Result ((signer.session.Session
    signer.session.ReadyBatch) × signer.values.Task) error.Error)
  := do
  let b ← signer.session.enough key1.committee parties
  if b
  then
    let s := alloc.vec.Vec.deref key1.report
    let s1 ← signer.values.Committee.as_bytes key1.committee
    let opened ←
      coordinator.Coordinator.packed s s1 parties attempts part fresh
    let r ← core.option.Option.ok_or opened error.Error.BadBatch
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (coordinator1, task1) := val
      let v ← signer.session.old parties
      let r1 ←
        signer.session.Session.open
          signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome
          coordinator1 v
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (val1, task1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((signer.session.Session signer.session.ReadyBatch) ×
          signer.values.Task) (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((signer.session.Session signer.session.ReadyBatch) ×
        signer.values.Task) (core.convert.FromSame error.Error) residual
  else ok (core.result.Result.Err error.Error.BadBatch)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<moulin_majority_full::signer::session::ReadyBatch>}::batch_on]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.SessionReadyBatch.batch_on
  (key1 : signer.values.Reported) (parties : Slice Std.U8) (attempts : Std.U8)
  (fresh : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result ((signer.session.Session
    signer.session.ReadyBatch) × signer.values.Task) error.Error)
  := do
  let b ← signer.session.enough key1.committee parties
  if b
  then
    let s := alloc.vec.Vec.deref key1.report
    let s1 ← signer.values.Committee.as_bytes key1.committee
    let o ← coordinator.Coordinator.batch s s1 parties attempts fresh
    let r ← core.option.Option.ok_or o error.Error.BadBatch
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (coordinator1, task1) := val
      let v ← signer.session.old parties
      let r1 ←
        signer.session.Session.open
          signer.session.ReadyBatch.Insts.Moulin_majority_fullSignerSessionOutcome
          coordinator1 v
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (val1, task1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((signer.session.Session signer.session.ReadyBatch) ×
          signer.values.Task) (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((signer.session.Session signer.session.ReadyBatch) ×
        signer.values.Task) (core.convert.FromSame error.Error) residual
  else ok (core.result.Result.Err error.Error.BadBatch)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<[u8; 64usize]>}::resharing]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.SessionArrayU864.resharing_loop.body
  (iter : core.ops.range.Range Std.U8)
  (places : alloc.vec.Vec signer.session.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (alloc.vec.Vec
    signer.session.Party)) (alloc.vec.Vec signer.session.Party))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done places)
  | some place =>
    let i ← place + 1#u8
    let places1 ← alloc.vec.Vec.push places (signer.session.Party.New i)
    ok (cont (iter1, places1))

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<[u8; 64usize]>}::resharing]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.SessionArrayU864.resharing_loop
  (iter : core.ops.range.Range Std.U8)
  (places : alloc.vec.Vec signer.session.Party) :
  Result (alloc.vec.Vec signer.session.Party)
  := do
  loop
    (fun (iter1, places1) =>
      signer.session.SessionArrayU864.resharing_loop.body iter1 places1)
    (iter, places)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<[u8; 64usize]>}::resharing]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.SessionArrayU864.resharing
  (key1 : signer.values.Reported) (parties : Slice Std.U8)
  (new : signer.values.Committee) :
  Result (core.result.Result ((signer.session.Session (Array Std.U8 64#usize))
    × signer.values.Task) error.Error)
  := do
  let b ← signer.session.enough key1.committee parties
  if b
  then
    let r ← signer.values.Committee.may_reshare_to key1.committee new
    let b1 ← core.result.Result.is_ok r
    if b1
    then
      let s := alloc.vec.Vec.deref key1.report
      let s1 ← signer.values.Committee.as_bytes key1.committee
      let s2 ← signer.values.Committee.as_bytes new
      let opened ← coordinator.Coordinator.resharing s s1 parties s2
      let r1 ← core.option.Option.ok_or opened error.Error.BadResharing
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (coordinator1, task1) := val
        let places ← signer.session.old parties
        let i ← signer.values.Committee.parties new
        let places1 ←
          signer.session.SessionArrayU864.resharing_loop
            { start := 0#u8, «end» := i } places
        let r2 ←
          signer.session.Session.open
            ArrayU864.Insts.Moulin_majority_fullSignerSessionOutcome
            coordinator1 places1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (val1, task1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((signer.session.Session (Array Std.U8 64#usize)) ×
            signer.values.Task) (core.convert.FromSame error.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((signer.session.Session (Array Std.U8 64#usize)) ×
          signer.values.Task) (core.convert.FromSame error.Error) residual
    else ok (core.result.Result.Err error.Error.BadResharing)
  else ok (core.result.Result.Err error.Error.BadResharing)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::parties]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.Session.parties_loop.body
  (v : alloc.vec.Vec signer.session.Party)
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some place =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        signer.session.Party) v place
    match p with
    | signer.session.Party.Old party =>
      let parties1 ← alloc.vec.Vec.push parties party
      ok (cont (iter1, parties1))
    | signer.session.Party.New _ => ok (cont (iter1, parties))

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::parties]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.Session.parties_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec signer.session.Party) (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) => signer.session.Session.parties_loop.body v iter1
      parties1)
    (iter, parties)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::parties]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.parties
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.places
  signer.session.Session.parties_loop { start := 0#usize, «end» := i }
    self.places (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::places]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.impl.places
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) :
  Result (Slice signer.session.Party)
  := do
  ok (alloc.vec.Vec.deref self.places)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::replies]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.replies
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) (party : signer.session.Party)
  (message : Slice Std.U8) :
  Result ((core.result.Result (Option ((core.ops.range.Range Std.Usize) ×
    (alloc.vec.Vec link.Reply))) error.Error) × (signer.session.Session Out))
  := do
  let s := alloc.vec.Vec.deref self.places
  let r ← signer.session.place_of s party
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match self.coordinator with
    | none => ok (core.result.Result.Err error.Error.NoSuchRun, self)
    | some coordinator1 =>
      let (r1, coordinator2) ←
        coordinator.Coordinator.take coordinator1 val message
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none =>
          ok (core.result.Result.Ok none,
            { self with coordinator := (some coordinator2) })
        | some replies =>
          let b ← alloc.vec.Vec.is_empty Global replies
          if b
          then
            ok (core.result.Result.Ok (some
              ({ start := 0#usize, «end» := 0#usize }, replies)),
              { self with coordinator := (some coordinator2) })
          else
            let r2 ← coordinator.Coordinator.impl.readers coordinator2
            ok (core.result.Result.Ok (some (r2, replies)),
              { self with coordinator := (some coordinator2) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
            link.Reply))) error.Error.Insts.CoreConvertFromEnd residual
        ok (r2, { self with coordinator := (some coordinator2) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
        link.Reply))) (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.Session.take_loop.body
  {Out : Type} (self : signer.session.Session Out)
  (iter : core.ops.range.Range Std.Usize) (replies : alloc.vec.Vec link.Reply)
  (read : alloc.vec.Vec (Std.U8 × link.Reply)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Reply) × (alloc.vec.Vec (Std.U8 × link.Reply)))
    ((signer.session.Session Out) × (alloc.vec.Vec (Std.U8 × link.Reply))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, read))
  | some place =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        signer.session.Party) self.places place
    match p with
    | signer.session.Party.Old party =>
      let (r, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          link.Reply) replies place
      let r1 ← coordinator.blank 0#usize
      let (r2, r3) := core.mem.replace r r1
      let read1 ← alloc.vec.Vec.push read (party, r2)
      let replies1 := index_mut_back r3
      ok (cont (iter1, replies1, read1))
    | signer.session.Party.New _ => ok (cont (iter1, replies, read))

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.Session.take_loop
  {Out : Type} (iter : core.ops.range.Range Std.Usize)
  (self : signer.session.Session Out) (replies : alloc.vec.Vec link.Reply)
  (read : alloc.vec.Vec (Std.U8 × link.Reply)) :
  Result ((signer.session.Session Out) × (alloc.vec.Vec (Std.U8 × link.Reply)))
  := do
  loop
    (fun (iter1, replies1, read1) => signer.session.Session.take_loop.body self
      iter1 replies1 read1)
    (iter, replies, read)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.take
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) (party : Std.U8) (message : Slice Std.U8)
  :
  Result ((core.result.Result (Option (alloc.vec.Vec (Std.U8 × link.Reply)))
    error.Error) × (signer.session.Session Out))
  := do
  let (r, self1) ←
    signer.session.Session.replies OutcomeInst self (signer.session.Party.Old
      party) message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok none, self1)
    | some p =>
      let (readers, replies) := p
      let (self2, read) ←
        signer.session.Session.take_loop readers self1 replies
          (alloc.vec.Vec.new (Std.U8 × link.Reply))
      ok (core.result.Result.Ok (some read), self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec (Std.U8 × link.Reply))) (core.convert.FromSame
        error.Error) residual
    ok (r1, self1)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take_at]: loop body 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.session.Session.take_at_loop.body
  {Out : Type} (self : signer.session.Session Out)
  (iter : core.ops.range.Range Std.Usize) (replies : alloc.vec.Vec link.Reply)
  (read : alloc.vec.Vec (signer.session.Party × link.Reply)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Reply) × (alloc.vec.Vec (signer.session.Party × link.Reply)))
    ((signer.session.Session Out) × (alloc.vec.Vec (signer.session.Party ×
    link.Reply))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, read))
  | some place =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        signer.session.Party) self.places place
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        link.Reply) replies place
    let r1 ← coordinator.blank 0#usize
    let (r2, r3) := core.mem.replace r r1
    let read1 ← alloc.vec.Vec.push read (p, r2)
    let replies1 := index_mut_back r3
    ok (cont (iter1, replies1, read1))

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take_at]: loop 0:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.session.Session.take_at_loop
  {Out : Type} (iter : core.ops.range.Range Std.Usize)
  (self : signer.session.Session Out) (replies : alloc.vec.Vec link.Reply)
  (read : alloc.vec.Vec (signer.session.Party × link.Reply)) :
  Result ((signer.session.Session Out) × (alloc.vec.Vec (signer.session.Party ×
    link.Reply)))
  := do
  loop
    (fun (iter1, replies1, read1) => signer.session.Session.take_at_loop.body
      self iter1 replies1 read1)
    (iter, replies, read)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take_at]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.take_at
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) (party : signer.session.Party)
  (message : Slice Std.U8) :
  Result ((core.result.Result (Option (alloc.vec.Vec (signer.session.Party ×
    link.Reply))) error.Error) × (signer.session.Session Out))
  := do
  let (r, self1) ←
    signer.session.Session.replies OutcomeInst self party message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok none, self1)
    | some p =>
      let (readers, replies) := p
      let (self2, read) ←
        signer.session.Session.take_at_loop readers self1 replies
          (alloc.vec.Vec.new (signer.session.Party × link.Reply))
      ok (core.result.Result.Ok (some read), self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec (signer.session.Party × link.Reply)))
        (core.convert.FromSame error.Error) residual
    ok (r1, self1)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::asks_disclosure]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.asks_disclosure
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) :
  Result Bool
  := do
  match self.coordinator with
  | none => ok false
  | some coordinator1 => coordinator.Coordinator.asks_disclosure coordinator1

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take_disclosure]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.take_disclosure
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) (party : Std.U8)
  (disclosure : Slice Std.U8) :
  Result ((core.result.Result Unit error.Error) × (signer.session.Session Out))
  := do
  let s := alloc.vec.Vec.deref self.places
  let r ← signer.session.place_of s (signer.session.Party.Old party)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match self.coordinator with
    | none => ok (core.result.Result.Err error.Error.NoSuchRun, self)
    | some coordinator1 =>
      let (r1, coordinator2) ←
        coordinator.Coordinator.take_disclosure coordinator1 val disclosure
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (),
          { self with coordinator := (some coordinator2) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit error.Error.Insts.CoreConvertFromEnd residual
        ok (r2, { self with coordinator := (some coordinator2) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::take_complaint]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.take_complaint
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) (party : Std.U8)
  (complaint : Slice Std.U8) :
  Result ((core.result.Result Unit error.Error) × (signer.session.Session Out))
  := do
  let s := alloc.vec.Vec.deref self.places
  let r ← signer.session.place_of s (signer.session.Party.Old party)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match self.coordinator with
    | none => ok (core.result.Result.Err error.Error.NoSuchRun, self)
    | some coordinator1 =>
      let (r1, coordinator2) ←
        coordinator.Coordinator.take_complaint coordinator1 val complaint
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (),
          { self with coordinator := (some coordinator2) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit error.Error.Insts.CoreConvertFromEnd residual
        ok (r2, { self with coordinator := (some coordinator2) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::finding]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.finding
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) (late : Bool) :
  Result (plan.Finding × (signer.session.Session Out))
  := do
  match self.coordinator with
  | none => let f ← coordinator.nothing
            ok (f, self)
  | some coordinator1 =>
    let (f, coordinator2) ← coordinator.Coordinator.finding coordinator1 late
    ok (f, { self with coordinator := (some coordinator2) })

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::noted]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.noted
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) :
  Result Bool
  := do
  match self.coordinator with
  | none => ok false
  | some coordinator1 => coordinator.Coordinator.impl.noted coordinator1

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::owing]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.owing
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) :
  Result (alloc.vec.Vec signer.session.Party)
  := do
  match self.coordinator with
  | none => ok (alloc.vec.Vec.new signer.session.Party)
  | some coordinator1 =>
    let s := alloc.vec.Vec.deref self.places
    let v ← coordinator.Coordinator.owing coordinator1
    let s1 := alloc.vec.Vec.deref v
    signer.session.parties_at s s1

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::Session<Out>}::advance]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.Session.advance
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.Session Out) :
  Result ((core.result.Result (Option Out) error.Error) ×
    (signer.session.Session Out))
  := do
  match self.coordinator with
  | none => ok (core.result.Result.Err error.Error.NoSuchRun, self)
  | some coordinator1 =>
    let (r, coordinator2) ← coordinator.Coordinator.turn coordinator1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | coordinator.Turn.Round =>
        ok (core.result.Result.Ok none,
          { self with coordinator := (some coordinator2) })
      | coordinator.Turn.Stored =>
        let s := alloc.vec.Vec.deref self.places
        let (r1, o) ←
          OutcomeInst.of coordinator.Turn.Stored (some coordinator2) s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (some val1),
            { self with coordinator := o })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option Out) (core.convert.FromSame error.Error) residual
          ok (r2, { self with coordinator := o })
      | coordinator.Turn.Ready =>
        let s := alloc.vec.Vec.deref self.places
        let (r1, o) ←
          OutcomeInst.of coordinator.Turn.Ready (some coordinator2) s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (some val1),
            { self with coordinator := o })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option Out) (core.convert.FromSame error.Error) residual
          ok (r2, { self with coordinator := o })
      | coordinator.Turn.Signed _ =>
        let s := alloc.vec.Vec.deref self.places
        let (r1, o) ← OutcomeInst.of val (some coordinator2) s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (some val1),
            { self with coordinator := o })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option Out) (core.convert.FromSame error.Error) residual
          ok (r2, { self with coordinator := o })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option Out) error.Error.Insts.CoreConvertFromEnd residual
      ok (r1, { self with coordinator := (some coordinator2) })

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::ReadyBatch}::parties]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.ReadyBatch.impl.parties
  (self : signer.session.ReadyBatch) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.parties)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::ReadyBatch}::complaint]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.ReadyBatch.complaint
  (self : signer.session.ReadyBatch) (party : Std.U8)
  (complaint : Slice Std.U8) :
  Result ((core.result.Result plan.Finding error.Error) ×
    signer.session.ReadyBatch)
  := do
  let s := alloc.vec.Vec.deref self.parties
  let v ← signer.session.old s
  let s1 := alloc.vec.Vec.deref v
  let r ← signer.session.place_of s1 (signer.session.Party.Old party)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, c) ←
      coordinator.Coordinator.take_last self.coordinator val complaint
    match r1 with
    | core.result.Result.Ok _ =>
      let (f, c1) ← coordinator.Coordinator.impl.found c
      ok (core.result.Result.Ok f, { self with coordinator := c1 })
    | core.result.Result.Err e =>
      match e with
      | End.Failed _ =>
        let (f, c1) ← coordinator.Coordinator.impl.found c
        ok (core.result.Result.Ok f, { self with coordinator := c1 })
      | End.FewCandidates =>
        let (f, c1) ← coordinator.Coordinator.impl.found c
        ok (core.result.Result.Ok f, { self with coordinator := c1 })
      | End.Disk =>
        let (f, c1) ← coordinator.Coordinator.impl.found c
        ok (core.result.Result.Ok f, { self with coordinator := c1 })
      | End.Source =>
        let (f, c1) ← coordinator.Coordinator.impl.found c
        ok (core.result.Result.Ok f, { self with coordinator := c1 })
      | End.BadMessage =>
        let (f, c1) ← coordinator.Coordinator.impl.found c
        ok (core.result.Result.Ok f, { self with coordinator := c1 })
      | End.NoRun =>
        ok (core.result.Result.Err error.Error.NoSuchRun,
          { self with coordinator := c })
      | End.Disclosed =>
        let (f, c1) ← coordinator.Coordinator.impl.found c
        ok (core.result.Result.Ok f, { self with coordinator := c1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        plan.Finding (core.convert.FromSame error.Error) residual
    ok (r1, self)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::ReadyBatch}::attempts_left]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.ReadyBatch.attempts_left
  (self : signer.session.ReadyBatch) : Result Std.Usize := do
  let b ← coordinator.Coordinator.impl.failed self.coordinator
  if b
  then ok 0#usize
  else
    let v ← coordinator.Coordinator.attempts self.coordinator
    ok (alloc.vec.Vec.len v)

/-- [moulin_majority_full::signer::session::{moulin_majority_full::signer::session::ReadyBatch}::signing_on]:
    Source: 'moulin/majority-full/src/signer/session.rs' -/
def _root_.moulin_majority_full.signer.session.ReadyBatch.signing_on
  {Out : Type} (OutcomeInst : signer.session.Outcome Out)
  (self : signer.session.ReadyBatch) (attempts : Std.Usize)
  (message : Slice Std.U8) :
  Result ((core.result.Result ((signer.session.Session Out) ×
    signer.values.Opening) error.Error) × signer.session.ReadyBatch)
  := do
  let left ← coordinator.Coordinator.attempts self.coordinator
  let i := alloc.vec.Vec.len left
  let count ← if attempts < i
              then ok attempts
              else ok (alloc.vec.Vec.len left)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      left { «end» := count }
  let (r, c) ← coordinator.Coordinator.signing self.coordinator s message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (coordinator1, opening) := val
    let s1 := alloc.vec.Vec.deref self.parties
    let v ← signer.session.old s1
    let r1 ← signer.session.Session.open OutcomeInst coordinator1 v
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val1, opening),
        { self with coordinator := c })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((signer.session.Session Out) × signer.values.Opening)
          (core.convert.FromSame error.Error) residual
      ok (r2, { self with coordinator := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((signer.session.Session Out) × signer.values.Opening)
        error.Error.Insts.CoreConvertFromEnd residual
    ok (r1, { self with coordinator := c })

end moulin_majority_full
