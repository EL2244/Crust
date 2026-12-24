-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.SeedEngineDispute.Funs.FirmDisputeWalk
import Rust.SeedEngineDispute.Funs.FirmDisputeWalkTake
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::MOST_QUESTIONS]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.dispute.MOST_QUESTIONS : Std.Usize := 32#usize

/-- [seed_engine::firm::dispute::{impl core::clone::Clone for seed_engine::firm::dispute::Read}::clone]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Read.Insts.CoreCloneClone.clone
  (self : firm.dispute.Read) : Result firm.dispute.Read := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::clone::Clone for seed_engine::firm::dispute::Read}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Read.Insts.CoreCloneClone : core.clone.Clone firm.dispute.Read
  := {
  clone := firm.dispute.Read.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::marker::Copy for seed_engine::firm::dispute::Read}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Read.Insts.CoreMarkerCopy : core.marker.Copy firm.dispute.Read
  := {
  cloneInst := firm.dispute.Read.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::marker::StructuralPartialEq for seed_engine::firm::dispute::Read}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Read.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.dispute.Read := {
}

/-- [seed_engine::firm::dispute::{impl core::cmp::PartialEq<seed_engine::firm::dispute::Read> for seed_engine::firm::dispute::Read}::eq]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Read.Insts.CoreCmpPartialEqRead.eq
  (self : firm.dispute.Read) (other : firm.dispute.Read) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | firm.dispute.Read.Lane __self_0 __self_1 =>
      match other with
      | firm.dispute.Read.Lane __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | firm.dispute.Read.Carried _ => fail panic
    | firm.dispute.Read.Carried __self_0 =>
      match other with
      | firm.dispute.Read.Lane _ _ => fail panic
      | firm.dispute.Read.Carried __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::cmp::PartialEq<seed_engine::firm::dispute::Read> for seed_engine::firm::dispute::Read}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
impl_def firm.dispute.Read.Insts.CoreCmpPartialEqRead : core.cmp.PartialEq
  firm.dispute.Read firm.dispute.Read := {
  eq := firm.dispute.Read.Insts.CoreCmpPartialEqRead.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.dispute.Read.Insts.CoreCmpPartialEqRead
}

/-- [seed_engine::firm::dispute::{impl core::cmp::Eq for seed_engine::firm::dispute::Read}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Read.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.dispute.Read) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::cmp::Eq for seed_engine::firm::dispute::Read}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Read.Insts.CoreCmpEq : core.cmp.Eq firm.dispute.Read := {
  partialEqInst := firm.dispute.Read.Insts.CoreCmpPartialEqRead
  assert_fields_are_eq :=
    firm.dispute.Read.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::dispute::Held::carried_wide]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[trait_default]
def _root_.seed_engine.firm.dispute.Held.carried_wide.default
  {Self : Type} (self : Self) (i : Std.Usize) :
  Result (Option (Array Std.U64 8#usize))
  := do
  ok none

/-- [seed_engine::firm::dispute::all_there]: loop body 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.all_there_loop.body
  (publics : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let d ← Slice.index_usize publics i
    let b : Bool ←
      match d with
      | store.Data.None => ok true
      | store.Data.Words _ => ok false
      | store.Data.Residues _ => ok false
      | store.Data.K _ => ok false
      | store.Data.F _ => ok false
      | store.Data.Wide _ => ok false
      | store.Data.L _ => ok false
      | store.Data.Six _ => ok false
      | store.Data.P _ => ok false
      | store.Data.Large _ => ok false
    ok (cont (iter1, all && (¬ b)))

/-- [seed_engine::firm::dispute::all_there]: loop 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.all_there_loop
  (iter : core.ops.range.Range Std.Usize) (publics : Slice store.Data)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => firm.dispute.all_there_loop.body publics iter1 all1)
    (iter, all)

/-- [seed_engine::firm::dispute::all_there]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.all_there (publics : Slice store.Data) : Result Bool := do
  let i := Slice.len publics
  firm.dispute.all_there_loop { start := 0#usize, «end» := i } publics true

/-- [seed_engine::firm::dispute::{impl core::clone::Clone for seed_engine::firm::dispute::Basic}::clone]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreCloneClone.clone
  (self : firm.dispute.Basic) : Result firm.dispute.Basic := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::clone::Clone for seed_engine::firm::dispute::Basic}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.Basic := {
  clone := firm.dispute.Basic.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::marker::Copy for seed_engine::firm::dispute::Basic}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.Basic := {
  cloneInst := firm.dispute.Basic.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::marker::StructuralPartialEq for seed_engine::firm::dispute::Basic}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.dispute.Basic := {
}

/-- [seed_engine::firm::dispute::{impl core::cmp::PartialEq<seed_engine::firm::dispute::Basic> for seed_engine::firm::dispute::Basic}::eq]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreCmpPartialEqBasic.eq
  (self : firm.dispute.Basic) (other : firm.dispute.Basic) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | firm.dispute.Basic.Join => ok true
    | firm.dispute.Basic.Word __self_0 =>
      match other with
      | firm.dispute.Basic.Join => ok true
      | firm.dispute.Basic.Word __arg1_0 =>
        program.Ring.Insts.CoreCmpPartialEqRing.eq __self_0 __arg1_0
      | firm.dispute.Basic.Lane _ _ => ok true
      | firm.dispute.Basic.Carried _ _ => ok true
    | firm.dispute.Basic.Lane __self_0 __self_1 =>
      match other with
      | firm.dispute.Basic.Join => ok true
      | firm.dispute.Basic.Word _ => ok true
      | firm.dispute.Basic.Lane __arg1_0 __arg1_1 =>
        let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq __self_0 __arg1_0
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | firm.dispute.Basic.Carried _ _ => ok true
    | firm.dispute.Basic.Carried __self_0 __self_1 =>
      match other with
      | firm.dispute.Basic.Join => ok true
      | firm.dispute.Basic.Word _ => ok true
      | firm.dispute.Basic.Lane _ _ => ok true
      | firm.dispute.Basic.Carried __arg1_0 __arg1_1 =>
        let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq __self_0 __arg1_0
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
  else ok false

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::cmp::PartialEq<seed_engine::firm::dispute::Basic> for seed_engine::firm::dispute::Basic}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
impl_def firm.dispute.Basic.Insts.CoreCmpPartialEqBasic : core.cmp.PartialEq
  firm.dispute.Basic firm.dispute.Basic := {
  eq := firm.dispute.Basic.Insts.CoreCmpPartialEqBasic.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.dispute.Basic.Insts.CoreCmpPartialEqBasic
}

/-- [seed_engine::firm::dispute::{impl core::cmp::Eq for seed_engine::firm::dispute::Basic}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.dispute.Basic) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::dispute::{impl core::cmp::Eq for seed_engine::firm::dispute::Basic}]
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.Basic.Insts.CoreCmpEq : core.cmp.Eq firm.dispute.Basic := {
  partialEqInst := firm.dispute.Basic.Insts.CoreCmpPartialEqBasic
  assert_fields_are_eq :=
    firm.dispute.Basic.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Branch}::new]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Branch.new
  (v : firm.dispute.sums.View) (ring : program.Ring) (i : Std.Usize) :
  Result (firm.dispute.Branch × firm.dispute.Next)
  := do
  match ring with
  | program.Ring.Bit =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.Residue =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.K =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new k.K.Insts.Seed_engineFirmDisputeFieldWhole v i
    ok (firm.dispute.Branch.K walk, next)
  | program.Ring.F =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fq.F.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.F walk, next)
  | program.Ring.Z _ =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.L _ =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole
        v i
    ok (firm.dispute.Branch.L walk, next)
  | program.Ring.P =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.Six =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.Short =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.P26 =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.Large =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)
  | program.Ring.Large6 =>
    let (walk, next) ←
      firm.dispute.walk.Walk.new fp.P.Insts.Seed_engineFirmDisputeFieldWhole v
        i
    ok (firm.dispute.Branch.P walk, next)

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Branch}::take]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Branch.take
  {O : Type} (OuterInst : firm.dispute.Outer O) (self : firm.dispute.Branch)
  (on : (firm.dispute.walk.Desk × firm.claims.Roster))
  (cache : firm.dispute.sums.Cache) (outer : O) («from» : Std.U32)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (firm.dispute.Next × firm.dispute.Branch × firm.dispute.sums.Cache)
  := do
  match self with
  | firm.dispute.Branch.None =>
    ok (firm.dispute.Next.End firm.Fault.Order, firm.dispute.Branch.None,
      cache)
  | firm.dispute.Branch.K walk =>
    let (n, walk1, cache1) ←
      firm.dispute.walk.take.Walk.take
        k.K.Insts.Seed_engineFirmDisputeFieldWhole OuterInst walk on cache
        outer «from» answers
    ok (n, firm.dispute.Branch.K walk1, cache1)
  | firm.dispute.Branch.F walk =>
    let (n, walk1, cache1) ←
      firm.dispute.walk.take.Walk.take
        fq.F.Insts.Seed_engineFirmDisputeFieldWhole OuterInst walk on cache
        outer «from» answers
    ok (n, firm.dispute.Branch.F walk1, cache1)
  | firm.dispute.Branch.P walk =>
    let (n, walk1, cache1) ←
      firm.dispute.walk.take.Walk.take
        fp.P.Insts.Seed_engineFirmDisputeFieldWhole OuterInst walk on cache
        outer «from» answers
    ok (n, firm.dispute.Branch.P walk1, cache1)
  | firm.dispute.Branch.L walk =>
    let (n, walk1, cache1) ←
      firm.dispute.walk.take.Walk.take
        lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole OuterInst walk on cache
        outer «from» answers
    ok (n, firm.dispute.Branch.L walk1, cache1)

/-- [seed_engine::firm::dispute::joins]: loop body 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.joins_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some j =>
    let v ← Slice.index_usize messages j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 32#usize }
    let k1 ← k.K.decode s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let words1 ← alloc.vec.Vec.push words (store.Data.K ret)
    ok (cont (iter1, words1))

/-- [seed_engine::firm::dispute::joins]: loop 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.joins_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (words : alloc.vec.Vec store.Data)
  :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, words1) => firm.dispute.joins_loop.body messages iter1 words1)
    (iter, words)

/-- [seed_engine::firm::dispute::joins]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.joins
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i := Slice.len messages
  firm.dispute.joins_loop { start := 0#usize, «end» := i } messages
    (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::dispute::entries]: loop body 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.entries_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (back : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let first ← i - back
    let v1 ← Slice.index_usize messages j
    let i1 ← first + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := first, «end» := i1 }
    let entry ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i2 ← len + 32#usize
    let entry1 ← alloc.vec.Vec.resize core.clone.CloneU8 entry i2 0#u8
    let out1 ← alloc.vec.Vec.push out entry1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::entries]: loop 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.entries_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (back : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => firm.dispute.entries_loop.body messages back len
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::entries]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.entries
  (messages : Slice (alloc.vec.Vec Std.U8)) (back : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len messages
  firm.dispute.entries_loop { start := 0#usize, «end» := i } messages back len
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [seed_engine::firm::dispute::failed]: loop body 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.failed_loop.body
  (rings : Slice program.Ring) (messages : Slice (alloc.vec.Vec Std.U8))
  (tail : Std.Usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice program.Ring) rings
        { «end» := i }
    let i1 ← program.Ring.elements s
    let i2 ← tail - i1
    let r ← Slice.index_usize rings i
    let i3 ← program.Ring.bytes r 1#usize
    let entries ← firm.dispute.entries messages i2 i3
    let i4 ← i + 1#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        program.Ring) rings { start := i, «end» := i4 }
    let s2 := alloc.vec.Vec.deref entries
    let r1 ← firm.tally.cancels s1 s2
    let (iter2, b) ←
      match r1 with
      | core.result.Result.Ok b1 => ok (iter1, b1)
      | core.result.Result.Err _ => ok (iter1, false)
    if b
    then ok (cont iter2)
    else ok (done o)

/-- [seed_engine::firm::dispute::failed]: loop 0:
    Source: 'seed-engine/src/firm/dispute.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.failed_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (messages : Slice (alloc.vec.Vec Std.U8)) (tail : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.dispute.failed_loop.body rings messages tail iter1)
    iter

/-- [seed_engine::firm::dispute::failed]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.failed
  (rings : Slice program.Ring) (messages : Slice (alloc.vec.Vec Std.U8))
  (tail : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len rings
  firm.dispute.failed_loop { start := 0#usize, «end» := i } rings messages tail

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Search}::first]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Search.first
  (self : firm.dispute.Search) :
  Result (firm.dispute.Next × firm.dispute.Search)
  := do
  let i := alloc.vec.Vec.len self.log
  if i = 1#usize
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U8))) self.log 0#usize
    let s := alloc.vec.Vec.deref v
    let v1 ← firm.dispute.joins s
    ok (firm.dispute.Next.Accounts firm.dispute.Basic.Join v1, self)
  else
    let s := alloc.vec.Vec.deref self.store.publics
    let b ← firm.dispute.all_there s
    if b
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.views 0#usize
      let s1 := alloc.vec.Vec.deref self.views
      let rings ← program.firm.Plan.rings_of self.plan 0#usize
      let s2 := alloc.vec.Vec.deref rings
      let i1 ← program.Plan.impl.rounds self.plan
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U8))) self.log i1
      let s3 := alloc.vec.Vec.deref v
      let i2 ← program.Plan.impl.rounds self.plan
      let (i3, _) ← program.firm.Plan.tails self.plan i2
      let o ← firm.dispute.failed s2 s3 i3
      match o with
      | none => ok (firm.dispute.Next.End firm.Fault.Order, self)
      | some i4 =>
        let r ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Ring) rings i4
        let (branch, next) ←
          firm.dispute.Branch.new
            {
              plan := self.plan,
              store := self.store,
              rid := a,
              views := s1,
              without := self.without
            } r i4
        ok (next, { self with branch })
    else ok (firm.dispute.Next.End firm.Fault.Order, self)

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Search}::begin]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Search.begin
  (relay1 : relay.Relay) (setup1 : Array Std.U8 64#usize) (without : Std.U64) :
  Result (firm.dispute.Search × firm.dispute.Next)
  := do
  let o ← relay.firm.Relay.passed relay1
  let failed ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool o
      (some false)
  let (plan, publics, views, log) ← relay.firm.Relay.into_parts relay1
  let cache ← firm.dispute.sums.Cache.new plan
  if failed && (¬ plan.run)
  then
    let (next, out) ←
      firm.dispute.Search.first
        {
          plan,
          store :=
            {
              points := (alloc.vec.Vec.new store.Data),
              values := (alloc.vec.Vec.new store.Data),
              publics,
              handed := (alloc.vec.Vec.new store.Data),
              stars :=
                (alloc.vec.Vec.new
                  ((program.Wire
                  ×
                  program.Wire)
                  ×
                  store.Data))
            },
          views,
          log,
          setup := setup1,
          cache,
          branch := firm.dispute.Branch.None,
          asked := 1#usize,
          without
        }
    ok (out, next)
  else
    ok
      ({
         plan,
         store :=
           {
             points := (alloc.vec.Vec.new store.Data),
             values := (alloc.vec.Vec.new store.Data),
             publics,
             handed := (alloc.vec.Vec.new store.Data),
             stars :=
               (alloc.vec.Vec.new ((program.Wire × program.Wire) × store.Data))
           },
         views,
         log,
         setup := setup1,
         cache,
         branch := firm.dispute.Branch.None,
         asked := 1#usize,
         without
       }, firm.dispute.Next.End firm.Fault.Order)

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Search}::new]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Search.new
  (relay1 : relay.Relay) (setup1 : Array Std.U8 64#usize) :
  Result (firm.dispute.Search × firm.dispute.Next)
  := do
  firm.dispute.Search.begin relay1 setup1 0#u64

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Search}::take]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Search.take
  {O : Type} (OuterInst : firm.dispute.Outer O) (self : firm.dispute.Search)
  (roster : firm.claims.Roster) (outer : O) («from» : Std.U32)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (firm.dispute.Next × firm.dispute.Search)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.views
  if b
  then ok (firm.dispute.Next.End firm.Fault.Order, self)
  else
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.views 0#usize
    let s := alloc.vec.Vec.deref self.views
    let s1 := alloc.vec.Vec.deref self.log
    let (next, b1, c) ←
      firm.dispute.Branch.take OuterInst self.branch
        ({
           v :=
             {
               plan := self.plan,
               store := self.store,
               rid := a,
               views := s,
               without := self.without
             },
           setup := self.setup,
           log := s1
         }, roster) self.cache outer «from» answers
    let b2 : Bool ←
      match next with
      | firm.dispute.Next.Ask _ _ => ok true
      | firm.dispute.Next.Key _ => ok false
      | firm.dispute.Next.Accounts _ _ => ok false
      | firm.dispute.Next.End _ => ok false
    let i ← lift (UScalar.cast_fromBool .Usize b2)
    let i1 ← self.asked + i
    if i1 > firm.dispute.MOST_QUESTIONS
    then
      ok (firm.dispute.Next.End firm.Fault.Order,
        { self with cache := c, branch := firm.dispute.Branch.None, asked := i1
        })
    else ok (next, { self with cache := c, branch := b1, asked := i1 })

/-- [seed_engine::firm::dispute::{seed_engine::firm::dispute::Search}::view]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.Search.view
  (self : firm.dispute.Search) :
  Result (program.Plan × (Slice (Array Std.U8 64#usize)))
  := do
  let s := alloc.vec.Vec.deref self.views
  ok (self.plan, s)

/-- [seed_engine::firm::dispute::key_point]:
    Source: 'seed-engine/src/firm/dispute.rs' -/
def _root_.seed_engine.firm.dispute.key_point
  (keys1 : keys.Keys) (roster : firm.claims.Roster) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← firm.spot.point keys1 roster request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, v) := val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end seed_engine
