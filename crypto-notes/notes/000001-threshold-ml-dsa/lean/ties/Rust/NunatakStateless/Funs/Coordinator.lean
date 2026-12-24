-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Adder
import Rust.NunatakStateless.Funs.Code
import Rust.NunatakStateless.Funs.CoreSrcOption
import Rust.NunatakStateless.Funs.Lib
import Rust.NunatakStateless.Funs.Link
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.Sign
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::coordinator::{impl core::clone::Clone for nunatak_stateless::coordinator::Status}::clone]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Status.Insts.CoreCloneClone.clone
  (self : coordinator.Status) : Result coordinator.Status := do
  match self with
  | coordinator.Status.Going => ok coordinator.Status.Going
  | coordinator.Status.Signed __self_0 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_0
    ok (coordinator.Status.Signed v)
  | coordinator.Status.Failed => ok coordinator.Status.Failed

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::clone::Clone for nunatak_stateless::coordinator::Status}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Status.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Status := {
  clone := coordinator.Status.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::marker::StructuralPartialEq for nunatak_stateless::coordinator::Status}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Status.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Status := {
}

/-- [nunatak_stateless::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::coordinator::Status> for nunatak_stateless::coordinator::Status}::eq]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Status.Insts.CoreCmpPartialEqStatus.eq
  (self : coordinator.Status) (other : coordinator.Status) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | coordinator.Status.Going => ok true
    | coordinator.Status.Signed __self_0 =>
      match other with
      | coordinator.Status.Going => ok true
      | coordinator.Status.Signed __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | coordinator.Status.Failed => ok true
    | coordinator.Status.Failed => ok true
  else ok false

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::coordinator::Status> for nunatak_stateless::coordinator::Status}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Status.Insts.CoreCmpPartialEqStatus : core.cmp.PartialEq
  coordinator.Status coordinator.Status := {
  eq := coordinator.Status.Insts.CoreCmpPartialEqStatus.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Status.Insts.CoreCmpPartialEqStatus
}

/-- [nunatak_stateless::coordinator::{impl core::cmp::Eq for nunatak_stateless::coordinator::Status}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Status.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Status) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::cmp::Eq for nunatak_stateless::coordinator::Status}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Status.Insts.CoreCmpEq : core.cmp.Eq coordinator.Status := {
  partialEqInst := coordinator.Status.Insts.CoreCmpPartialEqStatus
  assert_fields_are_eq :=
    coordinator.Status.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::owed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.owed
  (self : coordinator.Current) (m : Std.Usize) : Result Bool := do
  let b ← Array.index_usize self.done m
  if b
  then ok false
  else
    let o ← Array.index_usize self.replies m
    let b1 := core.option.Option.is_none o
    if b1
    then let b2 ← Array.index_usize self.asked m
         ok (¬ b2)
    else ok false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::request]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.request
  (self : coordinator.Current) (m : Std.Usize) : Result link.Request := do
  if self.round = 0#usize
  then
    let s ← link.Session.Insts.CoreCloneClone.clone self.session
    let v ← Array.index_usize self.given m
    let v1 ← alloc.vec.CloneVec.clone link.Given.Insts.CoreCloneClone v
    ok (link.Request.Start s v1)
  else
    let b ← Array.index_usize self.replay m
    if b
    then
      let s ← link.Session.Insts.CoreCloneClone.clone self.session
      let v ← Array.index_usize self.given m
      let v1 ← alloc.vec.CloneVec.clone link.Given.Insts.CoreCloneClone v
      let v2 ← Array.index_usize self.deliveries m
      let v3 ← alloc.vec.CloneVec.clone link.Delivery.Insts.CoreCloneClone v2
      ok (link.Request.Replay s v1 v3)
    else
      let v ← Array.index_usize self.deliveries m
      let i := alloc.vec.Vec.len v
      let last ← i - 1#usize
      let v1 ← Array.index_usize self.deliveries m
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          link.Delivery) v1 last
      let d1 ← link.Delivery.Insts.CoreCloneClone.clone d
      ok (link.Request.Next self.view d1)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::place_of]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.place_of
  (self : coordinator.Current) (party1 : Std.Usize) : Result Std.Usize := do
  let o ← link.Session.role_of self.session party1
  match o with
  | none => ok 3#usize
  | some role => adder.role_place role

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::last_reply]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.last_reply
  (self : coordinator.Current) (m : Std.Usize) : Result Std.Usize := do
  if m = 0#usize
  then self.exchanges + 2#usize
  else
    let b ←
      link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
        link.Kind.Nonces
    if b
    then self.exchanges + 4#usize
    else
      if m = 1#usize
      then self.exchanges + 7#usize
      else self.exchanges + 6#usize

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::may_report]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.may_report
  (self : coordinator.Current) (m : Std.Usize) : Result Bool := do
  let (self1, seventh) ←
    if m = 1#usize
    then
      do
      let b ←
        link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
          link.Kind.Attempts
      let b1 : Bool ←
        if b
        then do
             let i ← self.exchanges + 5#usize
             ok (self.round = i)
        else ok false
      ok (self, b1)
    else ok (self, false)
  if m > 0#usize
  then
    let i ← coordinator.Current.last_reply self1 m
    if self1.round = i
    then ok true
    else ok seventh
  else ok false

/-- [nunatak_stateless::coordinator::lists]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.lists_loop.body
  (listed : Slice Std.U32) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let i1 ← Slice.index_usize listed i
    if i1 = nu
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::lists]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.lists_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice Std.U32)
  (nu : Std.U32) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.lists_loop.body listed nu iter1 found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::lists]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.lists
  (listed : Slice Std.U32) (nu : Std.U32) : Result Bool := do
  let i := Slice.len listed
  coordinator.lists_loop { start := 0#usize, «end» := i } listed nu false

/-- [nunatak_stateless::coordinator::lists_item]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.lists_item_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (nu : Std.U32) (a : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    if i1 = nu
    then
      let (_, i2) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          Std.U32)) v i
      if i2 = a
      then ok (cont (iter1, true))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::lists_item]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.lists_item_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (nu : Std.U32) (a : Std.U32)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.lists_item_loop.body v nu a iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::lists_item]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.lists_item
  (session : link.Session) (nu : Std.U32) (a : Std.U32) : Result Bool := do
  let i := alloc.vec.Vec.len session.items
  coordinator.lists_item_loop { start := 0#usize, «end» := i } session.items nu
    a false

/-- [nunatak_stateless::coordinator::listed_fact]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.listed_fact
  (session : link.Session) (fact : link.Fact) : Result Bool := do
  let attempts ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq session.kind link.Kind.Attempts
  match fact with
  | link.Fact.Rounding nu _ =>
    if attempts
    then ok false
    else
      let v ← link.Session.nonces session
      let s := alloc.vec.Vec.deref v
      coordinator.lists s nu
  | link.Fact.Low nu a =>
    if attempts
    then coordinator.lists_item session nu a
    else ok false
  | link.Fact.High nu =>
    if attempts
    then
      let v ← link.Session.nonces session
      let s := alloc.vec.Vec.deref v
      coordinator.lists s nu
    else ok false

/-- [nunatak_stateless::coordinator::rounds]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.rounds (fact : link.Fact) (nu : Std.U32) : Result Bool := do
  match fact with
  | link.Fact.Rounding n _ => ok (n = nu)
  | link.Fact.Low _ _ => ok false
  | link.Fact.High _ => ok false

/-- [nunatak_stateless::coordinator::among]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.among_loop.body
  (facts : Slice link.Fact) (fact : link.Fact)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let f ← Slice.index_usize facts i
    let b ← link.Fact.Insts.CoreCmpPartialEqFact.eq f fact
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::among]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.among_loop
  (iter : core.ops.range.Range Std.Usize) (facts : Slice link.Fact)
  (fact : link.Fact) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.among_loop.body facts fact iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::among]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.among
  (facts : Slice link.Fact) (fact : link.Fact) : Result Bool := do
  let i := Slice.len facts
  coordinator.among_loop { start := 0#usize, «end» := i } facts fact false

/-- [nunatak_stateless::coordinator::decided]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.decided_loop.body
  (facts : Slice link.Fact) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let f ← Slice.index_usize facts i
    let b ← coordinator.rounds f nu
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::decided]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.decided_loop
  (iter : core.ops.range.Range Std.Usize) (facts : Slice link.Fact)
  (nu : Std.U32) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.decided_loop.body facts nu iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::decided]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.decided
  (facts : Slice link.Fact) (fact : link.Fact) : Result Bool := do
  match fact with
  | link.Fact.Rounding nu _ =>
    let i := Slice.len facts
    coordinator.decided_loop { start := 0#usize, «end» := i } facts nu false
  | link.Fact.Low _ _ => coordinator.among facts fact
  | link.Fact.High _ => coordinator.among facts fact

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::note_one]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.note_one
  (self : coordinator.Current) (m : Std.Usize) (fact : link.Fact) :
  Result (Bool × coordinator.Current)
  := do
  let listed ← coordinator.listed_fact self.session fact
  let v ← Array.index_usize self.told m
  let s := alloc.vec.Vec.deref v
  let again ← coordinator.decided s fact
  let (v1, index_mut_back) ← Array.index_mut_usize self.told m
  let f ← link.Fact.Insts.CoreCloneClone.clone fact
  let v2 ← alloc.vec.Vec.push v1 f
  if listed
  then let a := index_mut_back v2
       ok (¬ again, { self with told := a })
  else let a := index_mut_back v2
       ok (false, { self with told := a })

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::note]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.note_loop.body
  (m : Std.Usize) (report : Slice link.Reported)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Current ×
    Bool) (Bool × coordinator.Current))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, self))
  | some i =>
    if ok1
    then
      let r ← Slice.index_usize report i
      let (ok2, self1) ← coordinator.Current.note_one self m r.fact
      ok (cont (iter1, self1, ok2))
    else ok (cont (iter1, self, false))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::note]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.note_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (m : Std.Usize) (report : Slice link.Reported) (ok1 : Bool) :
  Result (Bool × coordinator.Current)
  := do
  loop
    (fun (iter1, self1, ok2) => coordinator.Current.note_loop.body m report
      iter1 self1 ok2)
    (iter, self, ok1)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::note]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.note
  (self : coordinator.Current) (m : Std.Usize) (report : Slice link.Reported) :
  Result (Bool × coordinator.Current)
  := do
  let b ← core.slice.Slice.is_empty report
  let ok1 ← if b
            then ok true
            else coordinator.Current.may_report self m
  let i := Slice.len report
  coordinator.Current.note_loop { start := 0#usize, «end» := i } self m report
    ok1

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::admit]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.admit
  (self : coordinator.Current) (m : Std.Usize) (r : link.Reply) :
  Result ((core.result.Result Unit Abort) × coordinator.Current)
  := do
  let o ← Array.index_usize r.out m
  let b := core.option.Option.is_some o
  if b
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let s := alloc.vec.Vec.deref r.report
    let (b1, self1) ← coordinator.Current.note self m s
    if b1
    then
      let i ← coordinator.Current.last_reply self1 m
      if r.done != (self1.round = i)
      then ok (core.result.Result.Err Abort.Order, self1)
      else ok (core.result.Result.Ok (), self1)
    else ok (core.result.Result.Err Abort.Malformed, self1)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::agreed]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.agreed_loop.body
  (a : Array (alloc.vec.Vec link.Fact) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some i =>
    if same
    then
      let v ← Array.index_usize a 2#usize
      let s := alloc.vec.Vec.deref v
      let v1 ← Array.index_usize a 1#usize
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Fact)
          v1 i
      let same1 ← coordinator.among s f
      ok (cont (iter1, same1))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::agreed]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.agreed_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec link.Fact) 3#usize) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => coordinator.Current.agreed_loop.body a iter1 same1)
    (iter, same)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::agreed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.agreed (self : coordinator.Current) : Result Bool := do
  let v ← Array.index_usize self.told 1#usize
  let i := alloc.vec.Vec.len v
  let v1 ← Array.index_usize self.told 2#usize
  let i1 := alloc.vec.Vec.len v1
  let v2 ← Array.index_usize self.told 1#usize
  let i2 := alloc.vec.Vec.len v2
  coordinator.Current.agreed_loop { start := 0#usize, «end» := i2 } self.told
    (i = i1)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::passed]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.passed_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (a : Array (alloc.vec.Vec link.Fact) 3#usize) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let (n, a1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    if n = nu
    then
      let v1 ← Array.index_usize a 2#usize
      let s := alloc.vec.Vec.deref v1
      let b ← coordinator.among s (link.Fact.Low n a1)
      if b
      then ok (cont (iter1, found))
      else ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::passed]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.passed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (a : Array (alloc.vec.Vec link.Fact) 3#usize) (nu : Std.U32) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.Current.passed_loop.body v a nu iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::passed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.passed
  (self : coordinator.Current) (nu : Std.U32) : Result Bool := do
  let i := alloc.vec.Vec.len self.session.items
  coordinator.Current.passed_loop { start := 0#usize, «end» := i }
    self.session.items self.told nu false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::owes_signature]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.owes_signature_loop.body
  (k : link.Kind) (i : Std.U8) (a : Array Std.Usize 3#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (a1 : Array (alloc.vec.Vec link.Given) 3#usize) (i1 : Std.Usize)
  (a2 : Array (alloc.vec.Vec link.Fact) 3#usize) (i2 : Std.Usize)
  (a3 : Array Std.U8 64#usize)
  (a4 : Array (alloc.vec.Vec link.Delivery) 3#usize) (a5 : Array Bool 3#usize)
  (a6 : Array (Option link.Reply) 3#usize) (a7 : Array Bool 3#usize)
  (a8 : Array (Array Std.U8 64#usize) 3#usize) (a9 : Array Bool 3#usize)
  (listed : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (free : Bool) (owed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done owed)
  | some i3 =>
    if free
    then
      let v2 ← Array.index_usize a2 2#usize
      let s := alloc.vec.Vec.deref v2
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          listed i3
      let b ← coordinator.among s (link.Fact.High i4)
      if b
      then ok (cont (iter1, true, owed))
      else
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            listed i3
        let owed1 ←
          coordinator.Current.passed
            {
              session :=
                { kind := k, plan := i, roles := a, message := v, items := v1 },
              given := a1,
              exchanges := i1,
              told := a2,
              round := i2,
              view := a3,
              deliveries := a4,
              done := a5,
              replies := a6,
              asked := a7,
              sent := a8,
              replay := a9
            } i5
        ok (cont (iter1, false, owed1))
    else ok (cont (iter1, false, owed))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::owes_signature]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.owes_signature_loop
  (iter : core.ops.range.Range Std.Usize) (k : link.Kind) (i : Std.U8)
  (a : Array Std.Usize 3#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U32 × Std.U32))
  (a1 : Array (alloc.vec.Vec link.Given) 3#usize) (i1 : Std.Usize)
  (a2 : Array (alloc.vec.Vec link.Fact) 3#usize) (i2 : Std.Usize)
  (a3 : Array Std.U8 64#usize)
  (a4 : Array (alloc.vec.Vec link.Delivery) 3#usize) (a5 : Array Bool 3#usize)
  (a6 : Array (Option link.Reply) 3#usize) (a7 : Array Bool 3#usize)
  (a8 : Array (Array Std.U8 64#usize) 3#usize) (a9 : Array Bool 3#usize)
  (listed : alloc.vec.Vec Std.U32) (free : Bool) (owed : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, free1, owed1) => coordinator.Current.owes_signature_loop.body
      k i a v v1 a1 i1 a2 i2 a3 a4 a5 a6 a7 a8 a9 listed iter1 free1 owed1)
    (iter, free, owed)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::owes_signature]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.owes_signature
  (self : coordinator.Current) : Result Bool := do
  let listed ← link.Session.nonces self.session
  let free ←
    link.Kind.Insts.CoreCmpPartialEqKind.eq self.session.kind
      link.Kind.Attempts
  let i := alloc.vec.Vec.len listed
  coordinator.Current.owes_signature_loop { start := 0#usize, «end» := i }
    self.session.kind self.session.plan self.session.roles self.session.message
    self.session.items self.given self.exchanges self.told self.round 
    self.view self.deliveries self.done self.replies self.asked self.sent
    self.replay listed free false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::all_replied]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.all_replied_loop.body
  (self : coordinator.Current) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let b ← Array.index_usize self.done m
    if b
    then ok (cont (iter1, all))
    else
      let o1 ← Array.index_usize self.replies m
      let b1 := core.option.Option.is_none o1
      if b1
      then ok (cont (iter1, false))
      else ok (cont (iter1, all))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::all_replied]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.all_replied_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => coordinator.Current.all_replied_loop.body self iter1
      all1)
    (iter, all)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::all_replied]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Current.all_replied
  (self : coordinator.Current) : Result Bool := do
  coordinator.Current.all_replied_loop { start := 0#usize, «end» := 3#usize }
    self true

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::slot]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.slot
  (self : coordinator.Current) (kd : Array Std.U8 64#usize) (i : Std.Usize)
  (l : Std.Usize) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let o ← Array.index_usize self.replies i
  match o with
  | none => ok none
  | some r =>
    let o1 ← Array.index_usize r.out l
    match o1 with
    | none => ok none
    | some m =>
      let s := alloc.vec.Vec.deref m
      let a ← link.slot_hash kd s
      ok (some a)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::slots]: loop body 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.slots_loop0_loop0.body
  (self : coordinator.Current) (kd : Array Std.U8 64#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option (Array
    Std.U8 64#usize)) 6#usize)) (Array (Option (Array Std.U8 64#usize))
    6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some l =>
    if l != i
    then
      let slot ← coordinator.Current.slot self kd i l
      let i1 ← link.slot_place i l
      let a ← Array.update slots i1 slot
      ok (cont (iter1, a))
    else ok (cont (iter1, slots))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::slots]: loop 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (kd : Array Std.U8 64#usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) (i : Std.Usize) :
  Result (Array (Option (Array Std.U8 64#usize)) 6#usize)
  := do
  loop
    (fun (iter1, slots1) => coordinator.Current.slots_loop0_loop0.body self kd
      i iter1 slots1)
    (iter, slots)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::slots]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.slots_loop0.body
  (self : coordinator.Current) (kd : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option (Array
    Std.U8 64#usize)) 6#usize)) (Array (Option (Array Std.U8 64#usize))
    6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let slots1 ←
      coordinator.Current.slots_loop0_loop0
        { start := 0#usize, «end» := 3#usize } self kd slots i
    ok (cont (iter1, slots1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::slots]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.slots_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (kd : Array Std.U8 64#usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) :
  Result (Array (Option (Array Std.U8 64#usize)) 6#usize)
  := do
  loop
    (fun (iter1, slots1) => coordinator.Current.slots_loop0.body self kd iter1
      slots1)
    (iter, slots)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::slots]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.slots
  (self : coordinator.Current) (kd : Array Std.U8 64#usize) :
  Result (Array (Option (Array Std.U8 64#usize)) 6#usize)
  := do
  let slots := Array.repeat 6#usize none
  coordinator.Current.slots_loop0 { start := 0#usize, «end» := 3#usize } self
    kd slots

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::finishes]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.finishes
  (self : coordinator.Current) (m : Std.Usize) : Result Bool := do
  let o ← Array.index_usize self.replies m
  match o with
  | none => ok false
  | some r => ok r.done

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::message]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.message
  (self : coordinator.Current) (l : Std.Usize) (m : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← Array.index_usize self.replies l
  match o with
  | none => ok none
  | some r =>
    let o1 ← Array.index_usize r.out m
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec
      core.clone.CloneU8) o1

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::inbox]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.inbox_loop.body
  (self : coordinator.Current) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (inbox : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (alloc.vec.Vec Std.U8)) 3#usize)) (Array (Option (alloc.vec.Vec Std.U8))
    3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inbox)
  | some l =>
    if l != m
    then
      let message ← coordinator.Current.message self l m
      massert (l < 3#usize)
      let (o1, index_mut_back) ← Array.index_mut_usize inbox l
      let inbox1 := index_mut_back o1
      let a ← Array.update inbox1 l message
      ok (cont (iter1, a))
    else ok (cont (iter1, inbox))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::inbox]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.inbox_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (m : Std.Usize) (inbox : Array (Option (alloc.vec.Vec Std.U8)) 3#usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
  := do
  loop
    (fun (iter1, inbox1) => coordinator.Current.inbox_loop.body self m iter1
      inbox1)
    (iter, inbox)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::inbox]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Current.inbox
  (self : coordinator.Current) (m : Std.Usize) :
  Result (Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
  := do
  coordinator.Current.inbox_loop { start := 0#usize, «end» := 3#usize } self m
    (Array.make 3#usize [ none, none, none ])

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::deliver]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Current.deliver_loop.body
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Current)
    coordinator.Current)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some m =>
    let b ← coordinator.Current.finishes self m
    let self1 ←
      if b
      then do
           let a ← Array.update self.done m true
           ok { self with done := a }
      else ok self
    let b1 ← Array.index_usize self1.done m
    if b1
    then ok (cont (iter1, self1))
    else
      let inbox ← coordinator.Current.inbox self1 m
      let (v, index_mut_back) ← Array.index_mut_usize self1.deliveries m
      let v1 ← alloc.vec.Vec.push v ({ inbox, slots } : link.Delivery)
      let a := index_mut_back v1
      ok (cont (iter1, { self1 with deliveries := a }))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::deliver]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Current.deliver_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Current)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) :
  Result coordinator.Current
  := do
  loop
    (fun (iter1, self1) => coordinator.Current.deliver_loop.body slots iter1
      self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Current}::deliver]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Current.deliver
  (self : coordinator.Current)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) :
  Result coordinator.Current
  := do
  let self1 ←
    coordinator.Current.deliver_loop { start := 0#usize, «end» := 3#usize }
      self slots
  let a ← link.next_view self1.view slots
  let i ← self1.round + 1#usize
  ok
    {
      self1
        with
        round := i,
        view := a,
        replies := (Array.make 3#usize [ none, none, none ])
    }

/-- [nunatak_stateless::coordinator::{impl core::clone::Clone for nunatak_stateless::coordinator::Counts}::clone]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::clone::Clone for nunatak_stateless::coordinator::Counts}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::marker::Copy for nunatak_stateless::coordinator::Counts}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [nunatak_stateless::coordinator::{impl core::default::Default for nunatak_stateless::coordinator::Counts}::default]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  ok
    {
      sessions := (core.default.DefaultUsize.default),
      nonce_sessions := (core.default.DefaultUsize.default),
      rounds := (core.default.DefaultUsize.default),
      attempts := (core.default.DefaultUsize.default),
      failed_triples := (core.default.DefaultUsize.default),
      replays := (core.default.DefaultUsize.default)
    }

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::default::Default for nunatak_stateless::coordinator::Counts}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::marker::StructuralPartialEq for nunatak_stateless::coordinator::Counts}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [nunatak_stateless::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::coordinator::Counts> for nunatak_stateless::coordinator::Counts}::eq]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.sessions = other.sessions
  then
    if self.nonce_sessions = other.nonce_sessions
    then
      if self.rounds = other.rounds
      then
        if self.attempts = other.attempts
        then
          if self.failed_triples = other.failed_triples
          then ok (self.replays = other.replays)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::cmp::PartialEq<nunatak_stateless::coordinator::Counts> for nunatak_stateless::coordinator::Counts}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [nunatak_stateless::coordinator::{impl core::cmp::Eq for nunatak_stateless::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::cmp::Eq for nunatak_stateless::coordinator::Counts}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::coordinator::{impl core::ops::drop::Drop for nunatak_stateless::coordinator::Coordinator}::drop]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.Insts.CoreOpsDropDrop.drop
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.fresh
  ok { self with fresh := a }

/-- Trait implementation: [nunatak_stateless::coordinator::{impl core::ops::drop::Drop for nunatak_stateless::coordinator::Coordinator}]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Coordinator.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  coordinator.Coordinator := {
  drop := coordinator.Coordinator.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::coordinator::SESSIONS_CAP]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.coordinator.SESSIONS_CAP : Result Std.Usize := 1024#usize * 1026#usize

/-- [nunatak_stateless::coordinator::PASSES]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.coordinator.PASSES : Std.Usize := 0#usize

/-- [nunatak_stateless::coordinator::REFUSALS_CAP]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.coordinator.REFUSALS_CAP : Std.Usize := 64#usize

/-- [nunatak_stateless::coordinator::triples_fit]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.triples_fit_loop.body
  (order : Slice (Array Std.Usize 3#usize))
  (iter : core.ops.range.Range Std.Usize) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fit)
  | some i =>
    let r ← Slice.index_usize order i
    let i1 ← Array.index_usize r 0#usize
    let (iter2, known) ←
      if i1 < params.PARTIES
      then
        do
        let i2 ← Array.index_usize r 1#usize
        let b : Bool ←
          if i2 < params.PARTIES
          then do
               let i3 ← Array.index_usize r 2#usize
               ok (i3 < params.PARTIES)
          else ok false
        ok (iter1, b)
      else ok (iter1, false)
    if known
    then
      let i2 ← Array.index_usize r 0#usize
      let i3 ← Array.index_usize r 1#usize
      if i2 = i3
      then ok (cont (iter2, false))
      else
        let i4 ← Array.index_usize r 0#usize
        let i5 ← Array.index_usize r 2#usize
        if i4 = i5
        then ok (cont (iter2, false))
        else
          let i6 ← Array.index_usize r 1#usize
          let i7 ← Array.index_usize r 2#usize
          if i6 = i7
          then ok (cont (iter2, false))
          else ok (cont (iter2, fit))
    else ok (cont (iter2, false))

/-- [nunatak_stateless::coordinator::triples_fit]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.triples_fit_loop
  (iter : core.ops.range.Range Std.Usize)
  (order : Slice (Array Std.Usize 3#usize)) (fit : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fit1) => coordinator.triples_fit_loop.body order iter1 fit1)
    (iter, fit)

/-- [nunatak_stateless::coordinator::triples_fit]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.triples_fit
  (order : Slice (Array Std.Usize 3#usize)) : Result Bool := do
  let i := Slice.len order
  coordinator.triples_fit_loop { start := 0#usize, «end» := i } order true

/-- [nunatak_stateless::coordinator::leading]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.leading
  (bytes1 : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let i := Slice.len bytes1
  if i >= 64#usize
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
        { «end» := 64#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    ok (to_slice_mut_back s2)
  else ok out

/-- [nunatak_stateless::coordinator::read_answer]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.read_answer
  (reply : core.result.Result (alloc.vec.Vec Std.U8) link.Stop) :
  Result (core.result.Result link.Reply link.Stop)
  := do
  match reply with
  | core.result.Result.Ok bytes1 =>
    let s := alloc.vec.Vec.deref bytes1
    let r ← link.Reply.decode s
    match r with
    | core.result.Result.Ok r1 => ok (core.result.Result.Ok r1)
    | core.result.Result.Err reason =>
      let s1 := alloc.vec.Vec.deref bytes1
      let a ← coordinator.leading s1
      ok (core.result.Result.Err { reason, answers := a })
  | core.result.Result.Err stop => ok (core.result.Result.Err stop)

/-- [nunatak_stateless::coordinator::named]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.named
  (answer : core.result.Result link.Reply link.Stop) :
  Result (Array Std.U8 64#usize)
  := do
  match answer with
  | core.result.Result.Ok r => ok r.answers
  | core.result.Result.Err stop => ok stop.answers

/-- [nunatak_stateless::coordinator::proof_in]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.proof_in
  (holding : coordinator.Holding) (party1 : Std.Usize)
  (others : Array Std.Usize 2#usize) :
  Result (Option link.Proof)
  := do
  let i ← Array.index_usize others 0#usize
  let a ← Array.index_usize holding.from party1
  let first ← Array.index_usize a i
  let i1 ← Array.index_usize others 1#usize
  let a1 ← Array.index_usize holding.from party1
  let second ← Array.index_usize a1 i1
  let own ← Array.index_usize holding.cookie party1
  match own with
  | none =>
    match first with
    | none => ok none
    | some a2 =>
      match second with
      | none => ok none
      | some b => ok (some (link.Proof.Pair a2 b))
  | some c => ok (some (link.Proof.Cookie c))

/-- [nunatak_stateless::coordinator::in_jar]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.in_jar_loop.body
  (a : Array (Array (Option (Array Std.U8 32#usize)) 4#usize) 4#usize)
  (party1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some y =>
    let a1 ← Array.index_usize a party1
    let o1 ← Array.index_usize a1 y
    let b := core.option.Option.is_some o1
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::in_jar]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.in_jar_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (Option (Array Std.U8 32#usize)) 4#usize) 4#usize)
  (party1 : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.in_jar_loop.body a party1 iter1 found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::in_jar]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.in_jar
  (holding : coordinator.Holding) (party1 : Std.Usize) : Result Bool := do
  let o ← Array.index_usize holding.cookie party1
  let found := core.option.Option.is_some o
  coordinator.in_jar_loop { start := 0#usize, «end» := params.PARTIES }
    holding.from party1 found

/-- [nunatak_stateless::coordinator::others_of]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.others_of_loop.body
  (roles : Array Std.Usize 3#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (others : Array Std.Usize 2#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × Std.Usize) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done others)
  | some i =>
    if i != m
    then
      let i1 ← Array.index_usize roles i
      let a ← Array.update others k i1
      let k1 ← k + 1#usize
      ok (cont (iter1, a, k1))
    else ok (cont (iter1, others, k))

/-- [nunatak_stateless::coordinator::others_of]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.others_of_loop
  (iter : core.ops.range.Range Std.Usize) (roles : Array Std.Usize 3#usize)
  (m : Std.Usize) (others : Array Std.Usize 2#usize) (k : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, others1, k1) => coordinator.others_of_loop.body roles m iter1
      others1 k1)
    (iter, others, k)

/-- [nunatak_stateless::coordinator::others_of]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.others_of
  (roles : Array Std.Usize 3#usize) (m : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let others := Array.repeat 2#usize 0#usize
  coordinator.others_of_loop { start := 0#usize, «end» := 3#usize } roles m
    others 0#usize

/-- [nunatak_stateless::coordinator::member]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.member
  (roles : Array Std.Usize 3#usize) (party1 : Std.Usize) : Result Bool := do
  let i ← Array.index_usize roles 0#usize
  if i = party1
  then ok true
  else
    let i1 ← Array.index_usize roles 1#usize
    if i1 = party1
    then ok true
    else let i2 ← Array.index_usize roles 2#usize
         ok (i2 = party1)

/-- [nunatak_stateless::coordinator::first_listed]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.first_listed_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (nu : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (first : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v j
    if i = nu
    then
      let (_, i1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          Std.U32)) v j
      if i1 < first
      then
        let (_, first1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            Std.U32)) v j
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [nunatak_stateless::coordinator::first_listed]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.first_listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (nu : Std.U32) (first : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, first1) => coordinator.first_listed_loop.body v nu iter1
      first1)
    (iter, first)

/-- [nunatak_stateless::coordinator::first_listed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.first_listed
  (session : link.Session) (nu : Std.U32) : Result Std.U32 := do
  let i := alloc.vec.Vec.len session.items
  coordinator.first_listed_loop { start := 0#usize, «end» := i } session.items
    nu params.LIMIT

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::new]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.new
  (pk : Slice Std.U8) (kd : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (fresh : Array Std.U8 32#usize) (plan : Std.U8)
  (live : Std.Usize) (spare : Std.Usize) (attempts : Std.Usize)
  (order : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (core.result.Result coordinator.Coordinator Abort)
  := do
  let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 pk
  let r ← core.option.Option.ok_or o Abort.Key
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let span ← lift (UScalar.cast .Usize params.NONCE_SPAN)
    if live = 0#usize
    then ok (core.result.Result.Err Abort.Order)
    else
      if live > span
      then ok (core.result.Result.Err Abort.Order)
      else
        if spare > 8#usize
        then ok (core.result.Result.Err Abort.Order)
        else
          let i ← live + spare
          if i > 8#usize
          then ok (core.result.Result.Err Abort.Order)
          else
            if attempts = 0#usize
            then ok (core.result.Result.Err Abort.Order)
            else
              if attempts > 16#usize
              then ok (core.result.Result.Err Abort.Order)
              else
                let b ← alloc.vec.Vec.is_empty Global order
                if b
                then ok (core.result.Result.Err Abort.Order)
                else
                  let s := alloc.vec.Vec.deref order
                  let b1 ← coordinator.triples_fit s
                  if b1
                  then
                    if plan > 1#u8
                    then ok (core.result.Result.Err Abort.Order)
                    else
                      let a := Array.repeat 32#usize 0#u8
                      let s1 ← lift (Array.to_slice fresh)
                      let s2 ← lift (Array.to_slice a)
                      let b2 ← code.same s1 s2
                      if b2
                      then ok (core.result.Result.Err Abort.Order)
                      else
                        let o1 ← link.formatted ctx message
                        let r1 ← core.option.Option.ok_or o1 Abort.Order
                        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                        match cf1 with
                        | core.ops.control_flow.ControlFlow.Continue val1 =>
                          let s3 := alloc.vec.Vec.deref val1
                          let mu ← sign.mu val.tr s3
                          let a1 ← link.boxed fresh
                          let a2 := Array.repeat 4#usize 0#u8
                          let a3 := Array.repeat 4#usize a2
                          let c ←
                            coordinator.Counts.Insts.CoreDefaultDefault.default
                          let i1 ← coordinator.SESSIONS_CAP
                          ok (core.result.Result.Ok
                            {
                              kd,
                              mu,
                              message := val1,
                              «public» := val,
                              plan,
                              live,
                              spare,
                              attempts,
                              order,
                              triple := 0#usize,
                              sessions_in_triple := 0#usize,
                              jars := (alloc.vec.Vec.new coordinator.Holding),
                              current := none,
                              before := 0#usize,
                              status := coordinator.Status.Going,
                              failed :=
                                (alloc.vec.Vec.new (Array Std.Usize 3#usize)),
                              refusals :=
                                (alloc.vec.Vec.new (Std.Usize × Abort)),
                              sessions_cap := i1,
                              passes := coordinator.PASSES,
                              fresh := a1,
                              stamped := 0#u64,
                              draws := a3,
                              counts := c
                            })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            coordinator.Coordinator (core.convert.FromSame
                            Abort) residual
                  else ok (core.result.Result.Err Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      coordinator.Coordinator (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::status]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.impl.status
  (self : coordinator.Coordinator) : Result coordinator.Status := do
  ok self.status

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::roles]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.roles
  (self : coordinator.Coordinator) : Result (Array Std.Usize 3#usize) := do
  let i := alloc.vec.Vec.len self.order
  let i1 ← self.triple % i
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.Usize
    3#usize)) self.order i1

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::proof_at]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.proof_at
  (self : coordinator.Coordinator) (m : Std.Usize) («at» : Std.Usize) :
  Result (Option link.Proof)
  := do
  let roles ← coordinator.Coordinator.roles self
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Holding) self.jars «at»
  let i ← Array.index_usize roles m
  let a ← coordinator.others_of roles m
  coordinator.proof_in h i a

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::place_in_jars]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.place_in_jars_loop.body
  (v : alloc.vec.Vec coordinator.Holding) (fact : link.Fact)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) v i
    let b ← link.Fact.Insts.CoreCmpPartialEqFact.eq h.fact fact
    if b
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::place_in_jars]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.place_in_jars_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Holding) (fact : link.Fact) («at» : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => coordinator.Coordinator.place_in_jars_loop.body v fact
      iter1 at1)
    (iter, «at»)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::place_in_jars]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.place_in_jars
  (self : coordinator.Coordinator) (fact : link.Fact) : Result Std.Usize := do
  let «at» := alloc.vec.Vec.len self.jars
  let i := alloc.vec.Vec.len self.jars
  coordinator.Coordinator.place_in_jars_loop { start := 0#usize, «end» := i }
    self.jars fact «at»

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::proof_of]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.proof_of
  (self : coordinator.Coordinator) (m : Std.Usize) (fact : link.Fact) :
  Result (Option link.Proof)
  := do
  let «at» ← coordinator.Coordinator.place_in_jars self fact
  let i := alloc.vec.Vec.len self.jars
  if «at» = i
  then ok none
  else coordinator.Coordinator.proof_at self m «at»

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::given]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.given
  (self : coordinator.Coordinator) (m : Std.Usize) (fact : link.Fact) :
  Result (Option link.Given)
  := do
  let o ← coordinator.Coordinator.proof_of self m fact
  match o with
  | none => ok none
  | some proof =>
    let f ← link.Fact.Insts.CoreCloneClone.clone fact
    ok (some { fact := f, proof })

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::give]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.give
  (self : coordinator.Coordinator) (m : Std.Usize) (fact : link.Fact)
  (out : alloc.vec.Vec link.Given) :
  Result (alloc.vec.Vec link.Given)
  := do
  let o ← coordinator.Coordinator.given self m fact
  match o with
  | none => ok out
  | some g => alloc.vec.Vec.push out g

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::given_at]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.given_at
  (self : coordinator.Coordinator) (m : Std.Usize) («at» : Std.Usize) :
  Result (Option link.Given)
  := do
  let o ← coordinator.Coordinator.proof_at self m «at»
  match o with
  | none => ok none
  | some proof =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) self.jars «at»
    let f ← link.Fact.Insts.CoreCloneClone.clone h.fact
    ok (some { fact := f, proof })

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::rounding]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.rounding_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (m : Std.Usize) (nu : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (found : Option link.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option link.Given))
    (Option link.Given))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done found)
  | some i10 =>
    let b := core.option.Option.is_none found
    if b
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Holding) v2 i10
      let b1 ← coordinator.rounds h.fact nu
      if b1
      then
        let found1 ←
          coordinator.Coordinator.given_at
            {
              kd := a,
              mu := a1,
              message := v,
              «public» := pk,
              plan := i,
              live := i1,
              spare := i2,
              attempts := i3,
              order := v1,
              triple := i4,
              sessions_in_triple := i5,
              jars := v2,
              current := o,
              before := i6,
              status := s,
              failed := v3,
              refusals := v4,
              sessions_cap := i7,
              passes := i8,
              fresh := a2,
              stamped := i9,
              draws := a3,
              counts := c
            } m i10
        ok (cont (iter1, found1))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::rounding]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.rounding_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (i4 : Std.Usize) (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (m : Std.Usize) (nu : Std.U32) (found : Option link.Given) :
  Result (Option link.Given)
  := do
  loop
    (fun (iter1, found1) => coordinator.Coordinator.rounding_loop.body a a1 v
      pk i i1 i2 i3 v1 i4 i5 v2 o i6 s v3 v4 i7 i8 a2 i9 a3 c m nu iter1
      found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::rounding]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.rounding
  (self : coordinator.Coordinator) (m : Std.Usize) (nu : Std.U32) :
  Result (Option link.Given)
  := do
  let i := alloc.vec.Vec.len self.jars
  coordinator.Coordinator.rounding_loop { start := 0#usize, «end» := i }
    self.kd self.mu self.message self.public self.plan self.live self.spare
    self.attempts self.order self.triple self.sessions_in_triple self.jars
    self.current self.before self.status self.failed self.refusals
    self.sessions_cap self.passes self.fresh self.stamped self.draws
    self.counts m nu none

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_of_nonce]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_of_nonce_loop.body
  (self : coordinator.Coordinator) (m : Std.Usize) (nu : Std.U32)
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec link.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    link.Given)) (alloc.vec.Vec link.Given))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some a =>
    let out1 ← coordinator.Coordinator.give self m (link.Fact.Low nu a) out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_of_nonce]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_of_nonce_loop
  (iter : core.ops.range.Range Std.U32) (self : coordinator.Coordinator)
  (m : Std.Usize) (nu : Std.U32) (out : alloc.vec.Vec link.Given) :
  Result (alloc.vec.Vec link.Given)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.facts_of_nonce_loop.body self
      m nu iter1 out1)
    (iter, out)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_of_nonce]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.facts_of_nonce
  (self : coordinator.Coordinator) (m : Std.Usize) (session : link.Session)
  (nu : Std.U32) (out : alloc.vec.Vec link.Given) :
  Result (alloc.vec.Vec link.Given)
  := do
  let o ← coordinator.Coordinator.rounding self m nu
  let out1 ← match o with
             | none => ok out
             | some g => alloc.vec.Vec.push out g
  let i ← coordinator.first_listed session nu
  coordinator.Coordinator.facts_of_nonce_loop { start := 0#u32, «end» := i }
    self m nu out1

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_for]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_for_loop0.body
  (self : coordinator.Coordinator) (m : Std.Usize) (session : link.Session)
  (listed : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec link.Given) (greatest : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Given) × Std.U32) ((alloc.vec.Vec link.Given) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, greatest))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        listed i
    let out1 ← coordinator.Coordinator.facts_of_nonce self m session i1 out
    let greatest1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        listed i
    ok (cont (iter1, out1, greatest1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_for]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_for_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (m : Std.Usize) (session : link.Session) (out : alloc.vec.Vec link.Given)
  (listed : alloc.vec.Vec Std.U32) (greatest : Std.U32) :
  Result ((alloc.vec.Vec link.Given) × Std.U32)
  := do
  loop
    (fun (iter1, out1, greatest1) =>
      coordinator.Coordinator.facts_for_loop0.body self m session listed iter1
      out1 greatest1)
    (iter, out, greatest)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_for]: loop body 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_for_loop1.body
  (self : coordinator.Coordinator) (m : Std.Usize)
  (listed : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec link.Given) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    link.Given)) (alloc.vec.Vec link.Given))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some nu =>
    let s := alloc.vec.Vec.deref listed
    let b ← coordinator.lists s nu
    if b
    then ok (cont (iter1, out))
    else
      let out1 ← coordinator.Coordinator.give self m (link.Fact.High nu) out
      ok (cont (iter1, out1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_for]: loop 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_for_loop1
  (iter : core.ops.range.Range Std.U32) (self : coordinator.Coordinator)
  (m : Std.Usize) (out : alloc.vec.Vec link.Given)
  (listed : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec link.Given)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.facts_for_loop1.body self m
      listed iter1 out1)
    (iter, out)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_for]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.facts_for
  (self : coordinator.Coordinator) (m : Std.Usize) (session : link.Session) :
  Result (alloc.vec.Vec link.Given)
  := do
  let listed ← link.Session.nonces session
  let i := alloc.vec.Vec.len listed
  let (out, greatest) ←
    coordinator.Coordinator.facts_for_loop0 { start := 0#usize, «end» := i }
      self m session (alloc.vec.Vec.new link.Given) listed 0#u32
  coordinator.Coordinator.facts_for_loop1 { start := 0#u32, «end» := greatest }
    self m out listed

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::both]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.both
  (self : coordinator.Coordinator) (fact : link.Fact) : Result Bool := do
  let o ← coordinator.Coordinator.proof_of self 1#usize fact
  let b := core.option.Option.is_some o
  if b
  then
    let o1 ← coordinator.Coordinator.proof_of self 2#usize fact
    ok (core.option.Option.is_some o1)
  else ok false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempt]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempt_loop.body
  (self : coordinator.Coordinator) (nu : Std.U32) (next : Std.U32) :
  Result (ControlFlow Std.U32 Std.U32)
  := do
  if next < params.LIMIT
  then
    let b ← coordinator.Coordinator.both self (link.Fact.Low nu next)
    if b
    then let next1 ← next + 1#u32
         ok (cont next1)
    else ok (done next)
  else ok (done next)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempt]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempt_loop
  (self : coordinator.Coordinator) (nu : Std.U32) (next : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun next1 => coordinator.Coordinator.next_attempt_loop.body self nu next1)
    next

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempt]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempt
  (self : coordinator.Coordinator) (nu : Std.U32) : Result Std.U32 := do
  coordinator.Coordinator.next_attempt_loop self nu 0#u32

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempts]: loop body 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempts_loop0_loop0.body
  (live : Slice Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (items : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec (Std.U32
    × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done items)
  | some a =>
    let i1 ← Slice.index_usize live i
    let items1 ← alloc.vec.Vec.push items (i1, a)
    ok (cont (iter1, items1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempts]: loop 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempts_loop0_loop0
  (iter : core.ops.range.Range Std.U32) (live : Slice Std.U32)
  (items : alloc.vec.Vec (Std.U32 × Std.U32)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, items1) =>
      coordinator.Coordinator.next_attempts_loop0_loop0.body live i iter1
      items1)
    (iter, items)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempts]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempts_loop0.body
  (self : coordinator.Coordinator) (live : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items)
  | some i =>
    let i1 ← Slice.index_usize live i
    let next ← coordinator.Coordinator.next_attempt self i1
    let i2 ← lift (UScalar.cast .U32 self.attempts)
    let i3 ← next + i2
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i3 params.LIMIT
    let items1 ←
      coordinator.Coordinator.next_attempts_loop0_loop0
        { start := next, «end» := i4 } live items i
    ok (cont (iter1, items1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempts]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempts_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (live : Slice Std.U32) (items : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, items1) => coordinator.Coordinator.next_attempts_loop0.body
      self live iter1 items1)
    (iter, items)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::next_attempts]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.next_attempts
  (self : coordinator.Coordinator) (live : Slice Std.U32) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  let i := Slice.len live
  coordinator.Coordinator.next_attempts_loop0 { start := 0#usize, «end» := i }
    self live (alloc.vec.Vec.new (Std.U32 × Std.U32))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::has_rounding]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.has_rounding
  (self : coordinator.Coordinator) (nu : Std.U32) : Result Bool := do
  let o ← coordinator.Coordinator.rounding self 1#usize nu
  let b := core.option.Option.is_some o
  if b
  then
    let o1 ← coordinator.Coordinator.rounding self 2#usize nu
    ok (core.option.Option.is_some o1)
  else ok false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::unrounded]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.unrounded_loop0.body
  (self : coordinator.Coordinator) (live : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (fresh : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fresh)
  | some i =>
    let i1 ← Slice.index_usize live i
    let b ← coordinator.Coordinator.has_rounding self i1
    if b
    then ok (cont (iter1, fresh))
    else
      let i2 ← Slice.index_usize live i
      let fresh1 ← alloc.vec.Vec.push fresh (i2, 0#u32)
      ok (cont (iter1, fresh1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::unrounded]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.unrounded_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (live : Slice Std.U32) (fresh : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, fresh1) => coordinator.Coordinator.unrounded_loop0.body self
      live iter1 fresh1)
    (iter, fresh)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::unrounded]: loop body 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.unrounded_loop1.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (iter : core.ops.range.Range Std.U32)
  (fresh : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec (Std.U32
    × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o1 with
  | none => ok (done fresh)
  | some nu =>
    let b ←
      coordinator.Coordinator.both
        {
          kd := a,
          mu := a1,
          message := v,
          «public» := pk,
          plan := i,
          live := i1,
          spare := i2,
          attempts := i3,
          order := v1,
          triple := i4,
          sessions_in_triple := i5,
          jars := v2,
          current := o,
          before := i6,
          status := s,
          failed := v3,
          refusals := v4,
          sessions_cap := i7,
          passes := i8,
          fresh := a2,
          stamped := i9,
          draws := a3,
          counts := c
        } (link.Fact.High nu)
    if b
    then ok (cont (iter1, fresh))
    else
      let b1 ←
        coordinator.Coordinator.has_rounding
          {
            kd := a,
            mu := a1,
            message := v,
            «public» := pk,
            plan := i,
            live := i1,
            spare := i2,
            attempts := i3,
            order := v1,
            triple := i4,
            sessions_in_triple := i5,
            jars := v2,
            current := o,
            before := i6,
            status := s,
            failed := v3,
            refusals := v4,
            sessions_cap := i7,
            passes := i8,
            fresh := a2,
            stamped := i9,
            draws := a3,
            counts := c
          } nu
      if b1
      then ok (cont (iter1, fresh))
      else
        let fresh1 ← alloc.vec.Vec.push fresh (nu, 0#u32)
        ok (cont (iter1, fresh1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::unrounded]: loop 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.unrounded_loop1
  (iter : core.ops.range.Range Std.U32) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (i4 : Std.Usize) (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (fresh : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, fresh1) => coordinator.Coordinator.unrounded_loop1.body a a1 v
      pk i i1 i2 i3 v1 i4 i5 v2 o i6 s v3 v4 i7 i8 a2 i9 a3 c iter1 fresh1)
    (iter, fresh)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::unrounded]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.unrounded
  (self : coordinator.Coordinator) (base : Std.U32) (live : Slice Std.U32) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  let i := Slice.len live
  let fresh ←
    coordinator.Coordinator.unrounded_loop0 { start := 0#usize, «end» := i }
      self live (alloc.vec.Vec.new (Std.U32 × Std.U32))
  let b ← alloc.vec.Vec.is_empty Global fresh
  if b
  then ok fresh
  else
    let i1 ← self.live + self.spare
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← base + i2
    let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i3 params.LIMIT
    let i4 ← lift (UScalar.cast .U32 self.live)
    let i5 ← base + i4
    coordinator.Coordinator.unrounded_loop1 { start := i5, «end» } self.kd
      self.mu self.message self.public self.plan self.live self.spare
      self.attempts self.order self.triple self.sessions_in_triple self.jars
      self.current self.before self.status self.failed self.refusals
      self.sessions_cap self.passes self.fresh self.stamped self.draws
      self.counts fresh

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::live_nonces]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.live_nonces_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (iter : core.ops.range.Range Std.U32) (live : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o1 with
  | none => ok (done live)
  | some nu =>
    let b ←
      coordinator.Coordinator.both
        {
          kd := a,
          mu := a1,
          message := v,
          «public» := pk,
          plan := i,
          live := i1,
          spare := i2,
          attempts := i3,
          order := v1,
          triple := i4,
          sessions_in_triple := i5,
          jars := v2,
          current := o,
          before := i6,
          status := s,
          failed := v3,
          refusals := v4,
          sessions_cap := i7,
          passes := i8,
          fresh := a2,
          stamped := i9,
          draws := a3,
          counts := c
        } (link.Fact.High nu)
    if b
    then ok (cont (iter1, live))
    else let live1 ← alloc.vec.Vec.push live nu
         ok (cont (iter1, live1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::live_nonces]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.live_nonces_loop
  (iter : core.ops.range.Range Std.U32) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (i4 : Std.Usize) (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (live : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, live1) => coordinator.Coordinator.live_nonces_loop.body a a1 v
      pk i i1 i2 i3 v1 i4 i5 v2 o i6 s v3 v4 i7 i8 a2 i9 a3 c iter1 live1)
    (iter, live)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::live_nonces]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.live_nonces
  (self : coordinator.Coordinator) (base : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← lift (UScalar.cast .U32 self.live)
  let i1 ← base + i
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i1 params.LIMIT
  coordinator.Coordinator.live_nonces_loop { start := base, «end» := i2 }
    self.kd self.mu self.message self.public self.plan self.live self.spare
    self.attempts self.order self.triple self.sessions_in_triple self.jars
    self.current self.before self.status self.failed self.refusals
    self.sessions_cap self.passes self.fresh self.stamped self.draws
    self.counts (alloc.vec.Vec.new Std.U32)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::least_open]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.least_open_loop.body
  (self : coordinator.Coordinator) (iter : core.ops.range.Range Std.U32)
  (base : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done base)
  | some nu =>
    if base = params.LIMIT
    then
      let b ← coordinator.Coordinator.both self (link.Fact.High nu)
      if b
      then ok (cont (iter1, base))
      else ok (cont (iter1, nu))
    else ok (cont (iter1, base))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::least_open]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.least_open_loop
  (iter : core.ops.range.Range Std.U32) (self : coordinator.Coordinator)
  (base : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, base1) => coordinator.Coordinator.least_open_loop.body self
      iter1 base1)
    (iter, base)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::least_open]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[reducible]
def _root_.nunatak_stateless.coordinator.Coordinator.least_open
  (self : coordinator.Coordinator) : Result Std.U32 := do
  coordinator.Coordinator.least_open_loop
    { start := 0#u32, «end» := params.LIMIT } self params.LIMIT

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::has_failed]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.has_failed_loop.body
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (roles : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 3#usize)) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a roles
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::has_failed]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.has_failed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (roles : Array Std.Usize 3#usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => coordinator.Coordinator.has_failed_loop.body v
      roles iter1 found1)
    (iter, found)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::has_failed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.has_failed
  (self : coordinator.Coordinator) (roles : Array Std.Usize 3#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.failed
  coordinator.Coordinator.has_failed_loop { start := 0#usize, «end» := i }
    self.failed roles false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::out_of_passes]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.out_of_passes
  (self : coordinator.Coordinator) : Result Bool := do
  if self.passes > 0#usize
  then
    let i := alloc.vec.Vec.len self.order
    let i1 ← self.triple / i
    ok (i1 >= self.passes)
  else ok false

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::fail_triple]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.fail_triple
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let i ← self.counts.failed_triples + 1#usize
  let roles ←
    coordinator.Coordinator.roles
      {
        self
          with
          current := none, counts := { self.counts with failed_triples := i }
      }
  let b ←
    coordinator.Coordinator.has_failed
      {
        self
          with
          current := none, counts := { self.counts with failed_triples := i }
      } roles
  let v ← if b
          then ok self.failed
          else alloc.vec.Vec.push self.failed roles
  let i1 ← self.triple + 1#usize
  let b1 ←
    coordinator.Coordinator.out_of_passes
      {
        self
          with
          triple := i1,
          sessions_in_triple := 0#usize,
          current := none,
          failed := v,
          counts := { self.counts with failed_triples := i }
      }
  if b1
  then
    ok
      {
        self
          with
          triple := i1,
          sessions_in_triple := 0#usize,
          current := none,
          status := coordinator.Status.Failed,
          failed := v,
          counts := { self.counts with failed_triples := i }
      }
  else
    ok
      {
        self
          with
          triple := i1,
          sessions_in_triple := 0#usize,
          current := none,
          failed := v,
          counts := { self.counts with failed_triples := i }
      }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::progress]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.progress_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done n)
  | some i10 =>
    let o2 ←
      coordinator.Coordinator.proof_at
        {
          kd := a,
          mu := a1,
          message := v,
          «public» := pk,
          plan := i,
          live := i1,
          spare := i2,
          attempts := i3,
          order := v1,
          triple := i4,
          sessions_in_triple := i5,
          jars := v2,
          current := o,
          before := i6,
          status := s,
          failed := v3,
          refusals := v4,
          sessions_cap := i7,
          passes := i8,
          fresh := a2,
          stamped := i9,
          draws := a3,
          counts := c
        } 1#usize i10
    let b := core.option.Option.is_some o2
    if b
    then
      let o3 ←
        coordinator.Coordinator.proof_at
          {
            kd := a,
            mu := a1,
            message := v,
            «public» := pk,
            plan := i,
            live := i1,
            spare := i2,
            attempts := i3,
            order := v1,
            triple := i4,
            sessions_in_triple := i5,
            jars := v2,
            current := o,
            before := i6,
            status := s,
            failed := v3,
            refusals := v4,
            sessions_cap := i7,
            passes := i8,
            fresh := a2,
            stamped := i9,
            draws := a3,
            counts := c
          } 2#usize i10
      let b1 := core.option.Option.is_some o3
      if b1
      then let n1 ← n + 1#usize
           ok (cont (iter1, n1))
      else ok (cont (iter1, n))
    else ok (cont (iter1, n))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::progress]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.progress_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (i4 : Std.Usize) (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) => coordinator.Coordinator.progress_loop.body a a1 v pk i
      i1 i2 i3 v1 i4 i5 v2 o i6 s v3 v4 i7 i8 a2 i9 a3 c iter1 n1)
    (iter, n)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::progress]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.progress
  (self : coordinator.Coordinator) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.jars
  coordinator.Coordinator.progress_loop { start := 0#usize, «end» := i }
    self.kd self.mu self.message self.public self.plan self.live self.spare
    self.attempts self.order self.triple self.sessions_in_triple self.jars
    self.current self.before self.status self.failed self.refusals
    self.sessions_cap self.passes self.fresh self.stamped self.draws
    self.counts 0#usize

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::plan_session]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.plan_session_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (i10 : Std.Usize)
  (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (kind : link.Kind) (a4 : Array Std.Usize 3#usize)
  (v5 : alloc.vec.Vec Std.U8) (items : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (given : Array (alloc.vec.Vec link.Given) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    link.Given) 3#usize)) (Array (alloc.vec.Vec link.Given) 3#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done given)
  | some m =>
    let v6 ←
      coordinator.Coordinator.facts_for
        {
          kd := a,
          mu := a1,
          message := v,
          «public» := pk,
          plan := i,
          live := i1,
          spare := i2,
          attempts := i3,
          order := v1,
          triple := i4,
          sessions_in_triple := i5,
          jars := v2,
          current := o,
          before := i6,
          status := s,
          failed := v3,
          refusals := v4,
          sessions_cap := i7,
          passes := i8,
          fresh := a2,
          stamped := i9,
          draws := a3,
          counts :=
            {
              sessions := i10,
              nonce_sessions := i11,
              rounds := i12,
              attempts := i13,
              failed_triples := i14,
              replays := i15
            }
        } m { kind, plan := i, roles := a4, message := v5, items }
    massert (m < 3#usize)
    let (v7, index_mut_back) ← Array.index_mut_usize given m
    let given1 := index_mut_back v7
    let a5 ← Array.update given1 m v6
    ok (cont (iter1, a5))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::plan_session]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.plan_session_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (i4 : Std.Usize) (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (i10 : Std.Usize)
  (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (kind : link.Kind) (a4 : Array Std.Usize 3#usize)
  (v5 : alloc.vec.Vec Std.U8) (items : alloc.vec.Vec (Std.U32 × Std.U32))
  (given : Array (alloc.vec.Vec link.Given) 3#usize) :
  Result (Array (alloc.vec.Vec link.Given) 3#usize)
  := do
  loop
    (fun (iter1, given1) => coordinator.Coordinator.plan_session_loop.body a a1
      v pk i i1 i2 i3 v1 i4 i5 v2 o i6 s v3 v4 i7 i8 a2 i9 a3 i10 i11 i12 i13
      i14 i15 kind a4 v5 items iter1 given1)
    (iter, given)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::plan_session]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.plan_session
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let b ← coordinator.Coordinator.out_of_passes self
  if b
  then ok { self with status := coordinator.Status.Failed }
  else
    if self.sessions_in_triple >= self.sessions_cap
    then coordinator.Coordinator.fail_triple self
    else
      let base ← coordinator.Coordinator.least_open self
      if base = params.LIMIT
      then ok { self with status := coordinator.Status.Failed }
      else
        let live ← coordinator.Coordinator.live_nonces self base
        let s := alloc.vec.Vec.deref live
        let items ← coordinator.Coordinator.unrounded self base s
        let b1 ← alloc.vec.Vec.is_empty Global items
        let (kind, items1) ←
          if b1
          then
            do
            let s1 := alloc.vec.Vec.deref live
            let items2 ← coordinator.Coordinator.next_attempts self s1
            ok (link.Kind.Attempts, items2)
          else ok (link.Kind.Nonces, items)
        let b2 ← alloc.vec.Vec.is_empty Global items1
        if b2
        then coordinator.Coordinator.fail_triple self
        else
          let b3 ←
            link.Kind.Insts.CoreCmpPartialEqKind.eq kind link.Kind.Nonces
          let (i, i1) ←
            if b3
            then
              do
              let i2 ← self.counts.nonce_sessions + 1#usize
              ok (i2, self.counts.attempts)
            else
              do
              let i2 := alloc.vec.Vec.len items1
              let i3 ← self.counts.attempts + i2
              ok (self.counts.nonce_sessions, i3)
          let a ←
            coordinator.Coordinator.roles
              {
                self
                  with
                  counts :=
                    { self.counts with nonce_sessions := i, attempts := i1 }
              }
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.message
          let b4 ←
            link.Kind.Insts.CoreCmpPartialEqKind.eq kind link.Kind.Attempts
          if b4
          then
            let given ←
              coordinator.Coordinator.plan_session_loop
                { start := 1#usize, «end» := 3#usize } self.kd self.mu
                self.message self.public self.plan self.live self.spare
                self.attempts self.order self.triple self.sessions_in_triple
                self.jars self.current self.before self.status self.failed
                self.refusals self.sessions_cap self.passes self.fresh
                self.stamped self.draws self.counts.sessions i
                self.counts.rounds i1 self.counts.failed_triples
                self.counts.replays kind a v items1
                (Array.make 3#usize [
                  alloc.vec.Vec.new link.Given, alloc.vec.Vec.new link.Given,
                  alloc.vec.Vec.new link.Given
                  ])
            let view ←
              link.Session.first_view
                {
                  kind,
                  plan := self.plan,
                  roles := a,
                  message := v,
                  items := items1
                } self.kd self.mu
            let o ←
              link.Session.adder_plan
                {
                  kind,
                  plan := self.plan,
                  roles := a,
                  message := v,
                  items := items1
                }
            let i2 ← lift (core.option.Option.unwrap_or o 0#usize)
            let p ← adder.plan_of i2
            let exchanges ← adder.Plan.exchanges p
            let i3 ←
              coordinator.Coordinator.progress
                {
                  self
                    with
                    counts :=
                      { self.counts with nonce_sessions := i, attempts := i1 }
                }
            let i4 ← self.sessions_in_triple + 1#usize
            let i5 ← self.counts.sessions + 1#usize
            let a1 := Array.repeat 3#usize false
            let a2 := Array.repeat 3#usize false
            let a3 := Array.repeat 64#usize 0#u8
            let a4 := Array.repeat 3#usize a3
            let a5 := Array.repeat 3#usize false
            ok
              {
                self
                  with
                  sessions_in_triple := i4,
                  current :=
                    (some
                      {
                        session :=
                          {
                            kind,
                            plan := self.plan,
                            roles := a,
                            message := v,
                            items := items1
                          },
                        given,
                        exchanges,
                        told :=
                          (Array.make 3#usize [
                            alloc.vec.Vec.new link.Fact, alloc.vec.Vec.new
                            link.Fact, alloc.vec.Vec.new link.Fact
                            ]),
                        round := 0#usize,
                        view,
                        deliveries :=
                          (Array.make 3#usize [
                            alloc.vec.Vec.new link.Delivery, alloc.vec.Vec.new
                            link.Delivery, alloc.vec.Vec.new link.Delivery
                            ]),
                        done := a1,
                        replies := (Array.make 3#usize [ none, none, none ]),
                        asked := a2,
                        sent := a4,
                        replay := a5
                      }),
                  before := i3,
                  counts :=
                    {
                      self.counts
                        with
                        sessions := i5, nonce_sessions := i, attempts := i1
                    }
              }
          else
            let view ←
              link.Session.first_view
                {
                  kind,
                  plan := self.plan,
                  roles := a,
                  message := v,
                  items := items1
                } self.kd self.mu
            let o ←
              link.Session.adder_plan
                {
                  kind,
                  plan := self.plan,
                  roles := a,
                  message := v,
                  items := items1
                }
            let i2 ← lift (core.option.Option.unwrap_or o 0#usize)
            let p ← adder.plan_of i2
            let exchanges ← adder.Plan.exchanges p
            let i3 ←
              coordinator.Coordinator.progress
                {
                  self
                    with
                    counts :=
                      { self.counts with nonce_sessions := i, attempts := i1 }
                }
            let i4 ← self.sessions_in_triple + 1#usize
            let i5 ← self.counts.sessions + 1#usize
            let a1 := Array.repeat 3#usize false
            let a2 := Array.repeat 3#usize false
            let a3 := Array.repeat 64#usize 0#u8
            let a4 := Array.repeat 3#usize a3
            let a5 := Array.repeat 3#usize false
            ok
              {
                self
                  with
                  sessions_in_triple := i4,
                  current :=
                    (some
                      {
                        session :=
                          {
                            kind,
                            plan := self.plan,
                            roles := a,
                            message := v,
                            items := items1
                          },
                        given :=
                          (Array.make 3#usize [
                            alloc.vec.Vec.new link.Given, alloc.vec.Vec.new
                            link.Given, alloc.vec.Vec.new link.Given
                            ]),
                        exchanges,
                        told :=
                          (Array.make 3#usize [
                            alloc.vec.Vec.new link.Fact, alloc.vec.Vec.new
                            link.Fact, alloc.vec.Vec.new link.Fact
                            ]),
                        round := 0#usize,
                        view,
                        deliveries :=
                          (Array.make 3#usize [
                            alloc.vec.Vec.new link.Delivery, alloc.vec.Vec.new
                            link.Delivery, alloc.vec.Vec.new link.Delivery
                            ]),
                        done := a1,
                        replies := (Array.make 3#usize [ none, none, none ]),
                        asked := a2,
                        sent := a4,
                        replay := a5
                      }),
                  before := i3,
                  counts :=
                    {
                      self.counts
                        with
                        sessions := i5, nonce_sessions := i, attempts := i1
                    }
              }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::ask]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) (cur : coordinator.Current) (m : Std.Usize)
  :
  Result ((Std.Usize × (alloc.vec.Vec Std.U8)) × coordinator.Coordinator ×
    coordinator.Current)
  := do
  let self1 ←
    if cur.round > 0#usize
    then
      do
      let b ← Array.index_usize cur.replay m
      if b
      then
        let i ← self.counts.replays + 1#usize
        ok { self with counts := { self.counts with replays := i } }
      else ok self
    else ok self
  let r ← coordinator.Current.request cur m
  let a ← link.stamp self1.fresh self1.kd self1.mu self1.stamped
  let bytes1 ← link.Request.encode r a
  let i ← lift (core.num.U64.wrapping_add self1.stamped 1#u64)
  let a1 ← Array.update cur.asked m true
  let s := alloc.vec.Vec.deref bytes1
  let a2 ← link.answers self1.kd s
  let a3 ← Array.update cur.sent m a2
  let i1 ← Array.index_usize cur.session.roles m
  ok ((i1, bytes1), { self1 with stamped := i },
    { cur with asked := a1, sent := a3 })

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::requests]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.requests_loop0.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (going : Bool) (tries : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 64#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × mldsa.verify.PublicKey × Std.U8 × Std.Usize ×
    Std.Usize × Std.Usize × (alloc.vec.Vec (Array Std.Usize 3#usize)) ×
    Std.Usize × Std.Usize × (alloc.vec.Vec coordinator.Holding) × (Option
    coordinator.Current) × Std.Usize × coordinator.Status × (alloc.vec.Vec
    (Array Std.Usize 3#usize)) × (alloc.vec.Vec (Std.Usize × Abort)) ×
    Std.Usize × Std.Usize × (Array Std.U8 32#usize) × Std.U64 × (Array (Array
    Std.U8 4#usize) 4#usize) × coordinator.Counts × Bool × Std.Usize) ((Array
    Std.U8 64#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
    mldsa.verify.PublicKey × Std.U8 × Std.Usize × Std.Usize × Std.Usize ×
    (alloc.vec.Vec (Array Std.Usize 3#usize)) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec coordinator.Holding) × (Option coordinator.Current) ×
    Std.Usize × coordinator.Status × (alloc.vec.Vec (Array Std.Usize 3#usize))
    × (alloc.vec.Vec (Std.Usize × Abort)) × Std.Usize × Std.Usize × (Array
    Std.U8 32#usize) × Std.U64 × (Array (Array Std.U8 4#usize) 4#usize) ×
    coordinator.Counts × Bool))
  := do
  if going
  then
    let b := core.option.Option.is_none o
    if b
    then
      let i10 := alloc.vec.Vec.len v1
      let self ←
        if tries > i10
        then
          ok
            ({
               kd := a,
               mu := a1,
               message := v,
               «public» := pk,
               plan := i,
               live := i1,
               spare := i2,
               attempts := i3,
               order := v1,
               triple := i4,
               sessions_in_triple := i5,
               jars := v2,
               current := o,
               before := i6,
               status := coordinator.Status.Failed,
               failed := v3,
               refusals := v4,
               sessions_cap := i7,
               passes := i8,
               fresh := a2,
               stamped := i9,
               draws := a3,
               counts := c
             } : coordinator.Coordinator)
        else
          coordinator.Coordinator.plan_session
            {
              kd := a,
              mu := a1,
              message := v,
              «public» := pk,
              plan := i,
              live := i1,
              spare := i2,
              attempts := i3,
              order := v1,
              triple := i4,
              sessions_in_triple := i5,
              jars := v2,
              current := o,
              before := i6,
              status := s,
              failed := v3,
              refusals := v4,
              sessions_cap := i7,
              passes := i8,
              fresh := a2,
              stamped := i9,
              draws := a3,
              counts := c
            }
      let tries1 ← tries + 1#usize
      let going1 ←
        coordinator.Status.Insts.CoreCmpPartialEqStatus.eq self.status
          coordinator.Status.Going
      ok (cont (self.kd, self.mu, self.message, self.public, self.plan,
        self.live, self.spare, self.attempts, self.order, self.triple,
        self.sessions_in_triple, self.jars, self.current, self.before,
        self.status, self.failed, self.refusals, self.sessions_cap,
        self.passes, self.fresh, self.stamped, self.draws, self.counts, going1,
        tries1))
    else
      ok (done (a, a1, v, pk, i, i1, i2, i3, v1, i4, i5, v2, o, i6, s, v3, v4,
        i7, i8, a2, i9, a3, c, true))
  else
    ok (done (a, a1, v, pk, i, i1, i2, i3, v1, i4, i5, v2, o, i6, s, v3, v4,
      i7, i8, a2, i9, a3, c, false))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::requests]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.requests_loop0
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.Usize 3#usize)) (i4 : Std.Usize)
  (i5 : Std.Usize) (v2 : alloc.vec.Vec coordinator.Holding)
  (o : Option coordinator.Current) (i6 : Std.Usize) (s : coordinator.Status)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (Std.Usize × Abort)) (i7 : Std.Usize) (i8 : Std.Usize)
  (a2 : Array Std.U8 32#usize) (i9 : Std.U64)
  (a3 : Array (Array Std.U8 4#usize) 4#usize) (c : coordinator.Counts)
  (going : Bool) (tries : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (Array Std.U8 64#usize) × (alloc.vec.Vec
    Std.U8) × mldsa.verify.PublicKey × Std.U8 × Std.Usize × Std.Usize ×
    Std.Usize × (alloc.vec.Vec (Array Std.Usize 3#usize)) × Std.Usize ×
    Std.Usize × (alloc.vec.Vec coordinator.Holding) × (Option
    coordinator.Current) × Std.Usize × coordinator.Status × (alloc.vec.Vec
    (Array Std.Usize 3#usize)) × (alloc.vec.Vec (Std.Usize × Abort)) ×
    Std.Usize × Std.Usize × (Array Std.U8 32#usize) × Std.U64 × (Array (Array
    Std.U8 4#usize) 4#usize) × coordinator.Counts × Bool)
  := do
  loop
    (fun (a4, a5, v5, pk1, i10, i11, i12, i13, v6, i14, i15, v7, o1, i16, s1,
      v8, v9, i17, i18, a6, i19, a7, c1, going1, tries1) =>
      coordinator.Coordinator.requests_loop0.body a4 a5 v5 pk1 i10 i11 i12 i13
      v6 i14 i15 v7 o1 i16 s1 v8 v9 i17 i18 a6 i19 a7 c1 going1 tries1)
    (a, a1, v, pk, i, i1, i2, i3, v1, i4, i5, v2, o, i6, s, v3, v4, i7, i8, a2,
      i9, a3, c, going, tries)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::requests]: loop body 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.requests_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (cur : coordinator.Current)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × coordinator.Current × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8)))) (coordinator.Coordinator × coordinator.Current ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cur, out))
  | some m =>
    let b ← coordinator.Current.owed cur m
    if b
    then
      let (p, self1, cur1) ← coordinator.Coordinator.ask self cur m
      let out1 ← alloc.vec.Vec.push out p
      ok (cont (iter1, self1, cur1, out1))
    else ok (cont (iter1, self, cur, out))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::requests]: loop 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.requests_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (cur : coordinator.Current)
  (out : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Coordinator × coordinator.Current × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, self1, cur1, out1) =>
      coordinator.Coordinator.requests_loop1.body iter1 self1 cur1 out1)
    (iter, self, cur, out)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::requests]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.requests
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  let going ←
    coordinator.Status.Insts.CoreCmpPartialEqStatus.eq self.status
      coordinator.Status.Going
  let (a, a1, v, pk, i, i1, i2, i3, v1, i4, i5, v2, o, i6, s, v3, v4, i7, i8,
    a2, i9, a3, c, going1) ←
    coordinator.Coordinator.requests_loop0 self.kd self.mu self.message
      self.public self.plan self.live self.spare self.attempts self.order
      self.triple self.sessions_in_triple self.jars self.current self.before
      self.status self.failed self.refusals self.sessions_cap self.passes
      self.fresh self.stamped self.draws self.counts going 0#usize
  if going1
  then
    let (o1, o2) := core.option.Option.take o
    match o1 with
    | none =>
      ok (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)),
        {
          kd := a,
          mu := a1,
          message := v,
          «public» := pk,
          plan := i,
          live := i1,
          spare := i2,
          attempts := i3,
          order := v1,
          triple := i4,
          sessions_in_triple := i5,
          jars := v2,
          current := o2,
          before := i6,
          status := s,
          failed := v3,
          refusals := v4,
          sessions_cap := i7,
          passes := i8,
          fresh := a2,
          stamped := i9,
          draws := a3,
          counts := c
        })
    | some c1 =>
      let (self1, cur, out) ←
        coordinator.Coordinator.requests_loop1
          { start := 0#usize, «end» := 3#usize }
          {
            kd := a,
            mu := a1,
            message := v,
            «public» := pk,
            plan := i,
            live := i1,
            spare := i2,
            attempts := i3,
            order := v1,
            triple := i4,
            sessions_in_triple := i5,
            jars := v2,
            current := o2,
            before := i6,
            status := s,
            failed := v3,
            refusals := v4,
            sessions_cap := i7,
            passes := i8,
            fresh := a2,
            stamped := i9,
            draws := a3,
            counts := c
          } c1 (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)))
      ok (out, { self1 with current := (some cur) })
  else
    ok (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec Std.U8)),
      {
        kd := a,
        mu := a1,
        message := v,
        «public» := pk,
        plan := i,
        live := i1,
        spare := i2,
        attempts := i3,
        order := v1,
        triple := i4,
        sessions_in_triple := i5,
        jars := v2,
        current := o,
        before := i6,
        status := s,
        failed := v3,
        refusals := v4,
        sessions_cap := i7,
        passes := i8,
        fresh := a2,
        stamped := i9,
        draws := a3,
        counts := c
      })

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::drop_proofs]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.drop_proofs
  (self : coordinator.Coordinator) (m : Std.Usize) (fact : link.Fact) :
  Result coordinator.Coordinator
  := do
  let roles ← coordinator.Coordinator.roles self
  let party1 ← Array.index_usize roles m
  let others ← coordinator.others_of roles m
  let «at» ← coordinator.Coordinator.place_in_jars self fact
  let i := alloc.vec.Vec.len self.jars
  if «at» < i
  then
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) self.jars «at»
    let a ← Array.update h.cookie party1 none
    let v := index_mut_back { h with cookie := a }
    let (h1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) v «at»
    let i1 ← Array.index_usize others 0#usize
    let (a1, index_mut_back2) ← Array.index_mut_usize h1.from party1
    let a2 ← Array.update a1 i1 none
    let a3 := index_mut_back2 a2
    let v1 := index_mut_back1 { h1 with «from» := a3 }
    let (h2, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) v1 «at»
    let i2 ← Array.index_usize others 1#usize
    let (a4, index_mut_back4) ← Array.index_mut_usize h2.from party1
    let a5 ← Array.update a4 i2 none
    let a6 := index_mut_back4 a5
    let v2 := index_mut_back3 { h2 with «from» := a6 }
    ok { self with jars := v2 }
  else ok self

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::unfile]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.unfile
  (self : coordinator.Coordinator) (m : Std.Usize) (fact : link.Fact) :
  Result coordinator.Coordinator
  := do
  let self1 ← coordinator.Coordinator.drop_proofs self m fact
  match fact with
  | link.Fact.Rounding _ _ => ok self1
  | link.Fact.Low _ _ => ok self1
  | link.Fact.High nu =>
    let i ← params.LIMIT - 1#u32
    coordinator.Coordinator.drop_proofs self1 m (link.Fact.Low nu i)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::refused]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.refused_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Abort)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Abort))) (alloc.vec.Vec (Std.Usize × Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let later ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Abort)) v i
    let i1 ← i - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Usize
        × Abort)) v i1
    let v1 := index_mut_back later
    ok (cont (iter1, v1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::refused]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.refused_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Abort)) :
  Result (alloc.vec.Vec (Std.Usize × Abort))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.refused_loop.body iter1 v1)
    (iter, v)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::refused]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.refused
  (self : coordinator.Coordinator) (party1 : Std.Usize) (reason : Abort) :
  Result coordinator.Coordinator
  := do
  let i := alloc.vec.Vec.len self.refusals
  if i < coordinator.REFUSALS_CAP
  then
    let v ← alloc.vec.Vec.push self.refusals (party1, reason)
    coordinator.Coordinator.fail_triple { self with refusals := v }
  else
    let v ←
      coordinator.Coordinator.refused_loop
        { start := 1#usize, «end» := coordinator.REFUSALS_CAP } self.refusals
    let i1 ← coordinator.REFUSALS_CAP - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Usize
        × Abort)) v i1
    let v1 := index_mut_back (party1, reason)
    coordinator.Coordinator.fail_triple { self with refusals := v1 }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal_loop0.body
  (a : Array (alloc.vec.Vec link.Given) 3#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let v ← Array.index_usize a m
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Given) v
        i
    let self1 ← coordinator.Coordinator.unfile self m g.fact
    ok (cont (iter1, self1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (a : Array (alloc.vec.Vec link.Given) 3#usize) (m : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.take_refusal_loop0.body a m
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]: loop body 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal_loop1.body
  (a : Array (alloc.vec.Vec link.Given) 3#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let v ← Array.index_usize a m
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Given) v
        i
    let self1 ← coordinator.Coordinator.unfile self m g.fact
    ok (cont (iter1, self1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]: loop 1:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (a : Array (alloc.vec.Vec link.Given) 3#usize) (m : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.take_refusal_loop1.body a m
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]: loop body 2:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal_loop2.body
  (a : Array (alloc.vec.Vec link.Given) 3#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let v ← Array.index_usize a m
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Given) v
        i
    let self1 ← coordinator.Coordinator.unfile self m g.fact
    ok (cont (iter1, self1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]: loop 2:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal_loop2
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (a : Array (alloc.vec.Vec link.Given) 3#usize) (m : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.take_refusal_loop2.body a m
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_refusal]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.take_refusal
  (self : coordinator.Coordinator) (cur : coordinator.Current) (m : Std.Usize)
  (reason : Abort) :
  Result coordinator.Coordinator
  := do
  let b ← Abort.Insts.CoreCmpPartialEqAbort.eq reason Abort.Cache
  if b
  then
    let b1 ← Array.index_usize cur.replay m
    if b1
    then
      let b2 ← Abort.Insts.CoreCmpPartialEqAbort.eq reason Abort.Fact
      if b2
      then
        let v ← Array.index_usize cur.given m
        let i := alloc.vec.Vec.len v
        let self1 ←
          coordinator.Coordinator.take_refusal_loop0
            { start := 0#usize, «end» := i } self cur.given m
        let i1 ← Array.index_usize cur.session.roles m
        coordinator.Coordinator.refused self1 i1 reason
      else
        let i ← Array.index_usize cur.session.roles m
        coordinator.Coordinator.refused self i reason
    else
      if cur.round > 0#usize
      then
        let a ← Array.update cur.replay m true
        ok { self with current := (some { cur with replay := a }) }
      else
        let b2 ← Abort.Insts.CoreCmpPartialEqAbort.eq reason Abort.Fact
        if b2
        then
          let v ← Array.index_usize cur.given m
          let i := alloc.vec.Vec.len v
          let self1 ←
            coordinator.Coordinator.take_refusal_loop1
              { start := 0#usize, «end» := i } self cur.given m
          let i1 ← Array.index_usize cur.session.roles m
          coordinator.Coordinator.refused self1 i1 reason
        else
          let i ← Array.index_usize cur.session.roles m
          coordinator.Coordinator.refused self i reason
  else
    let b1 ← Abort.Insts.CoreCmpPartialEqAbort.eq reason Abort.Fact
    if b1
    then
      let v ← Array.index_usize cur.given m
      let i := alloc.vec.Vec.len v
      let self1 ←
        coordinator.Coordinator.take_refusal_loop2
          { start := 0#usize, «end» := i } self cur.given m
      let i1 ← Array.index_usize cur.session.roles m
      coordinator.Coordinator.refused self1 i1 reason
    else
      let i ← Array.index_usize cur.session.roles m
      coordinator.Coordinator.refused self i reason

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::holding]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.holding
  (self : coordinator.Coordinator) (fact : link.Fact) :
  Result (Std.Usize × coordinator.Coordinator)
  := do
  let «at» ← coordinator.Coordinator.place_in_jars self fact
  let i := alloc.vec.Vec.len self.jars
  if «at» = i
  then
    let a := Array.repeat 4#usize none
    let «from» := Array.repeat 4#usize a
    let f ← link.Fact.Insts.CoreCloneClone.clone fact
    let a1 := Array.repeat 4#usize none
    let v ←
      alloc.vec.Vec.push self.jars ({ fact := f, cookie := a1, «from» } :
        coordinator.Holding)
    ok («at», { self with jars := v })
  else ok («at», self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file_one]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.file_one_loop.body
  (reporter : Std.Usize) (a : Array (Array Std.U8 32#usize) 4#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Holding) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Holding)) (alloc.vec.Vec coordinator.Holding))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    if x != reporter
    then
      let a1 := Array.repeat 32#usize 0#u8
      let a2 ← Array.index_usize a x
      let s ← lift (Array.to_slice a2)
      let s1 ← lift (Array.to_slice a1)
      let b ← code.same s s1
      if b
      then ok (cont (iter1, v))
      else
        let a3 ← Array.index_usize a x
        let (h, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            coordinator.Holding) v «at»
        let (a4, index_mut_back1) ← Array.index_mut_usize h.from x
        let a5 ← Array.update a4 reporter (some a3)
        let a6 := index_mut_back1 a5
        let v1 := index_mut_back { h with «from» := a6 }
        ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file_one]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.file_one_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Holding) (reporter : Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec coordinator.Holding)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.file_one_loop.body reporter a
      «at» iter1 v1)
    (iter, v)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file_one]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.file_one
  (self : coordinator.Coordinator) (reporter : Std.Usize) (r : link.Reported) :
  Result coordinator.Coordinator
  := do
  let («at», self1) ← coordinator.Coordinator.holding self r.fact
  let (h, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      coordinator.Holding) self1.jars «at»
  let a ← Array.update h.cookie reporter (some r.cookie)
  let v := index_mut_back { h with cookie := a }
  let v1 ←
    coordinator.Coordinator.file_one_loop
      { start := 0#usize, «end» := params.PARTIES } v reporter r.directed «at»
  ok { self1 with jars := v1 }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.file_loop.body
  (reporter : Std.Usize) (report : Slice link.Reported)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let r ← Slice.index_usize report i
    let self1 ← coordinator.Coordinator.file_one self reporter r
    ok (cont (iter1, self1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.file_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (reporter : Std.Usize) (report : Slice link.Reported) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.file_loop.body reporter
      report iter1 self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.file
  (self : coordinator.Coordinator) (reporter : Std.Usize)
  (report : Slice link.Reported) :
  Result coordinator.Coordinator
  := do
  let i := Slice.len report
  coordinator.Coordinator.file_loop { start := 0#usize, «end» := i } self
    reporter report

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::forget_triple]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.forget_triple_loop.body
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (roles : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize))) (alloc.vec.Vec (Array Std.Usize 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 3#usize)) v i
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqUsize a roles
    if b
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.Usize 3#usize)) v i
      let kept1 ← alloc.vec.Vec.push kept a1
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::forget_triple]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.forget_triple_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (roles : Array Std.Usize 3#usize)
  (kept : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 3#usize))
  := do
  loop
    (fun (iter1, kept1) => coordinator.Coordinator.forget_triple_loop.body v
      roles iter1 kept1)
    (iter, kept)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::forget_triple]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.forget_triple
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let roles ← coordinator.Coordinator.roles self
  let i := alloc.vec.Vec.len self.failed
  let kept := alloc.vec.Vec.with_capacity (Array Std.Usize 3#usize) i
  let i1 := alloc.vec.Vec.len self.failed
  let kept1 ←
    coordinator.Coordinator.forget_triple_loop
      { start := 0#usize, «end» := i1 } self.failed roles kept
  ok { self with failed := kept1 }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::signs]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.signs
  (self : coordinator.Coordinator) (signature : Option (alloc.vec.Vec Std.U8))
  :
  Result (Bool × coordinator.Coordinator)
  := do
  match signature with
  | none => ok (false, self)
  | some sig =>
    let s := alloc.vec.Vec.deref sig
    let b ← mldsa.verify.PublicKey.verify_mu self.public self.mu s
    if b
    then
      let i ← self.counts.rounds + 1#usize
      let self1 ←
        coordinator.Coordinator.forget_triple
          {
            self
              with
              status := (coordinator.Status.Signed sig),
              counts := { self.counts with rounds := i }
          }
      ok (true, { self1 with current := none })
    else ok (false, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::end_session]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.end_session
  (self : coordinator.Coordinator) (cur : coordinator.Current) :
  Result coordinator.Coordinator
  := do
  let b ← coordinator.Current.agreed cur
  if b
  then
    let b1 ← coordinator.Current.owes_signature cur
    if b1
    then coordinator.Coordinator.fail_triple self
    else
      let i ← coordinator.Coordinator.progress self
      if i <= self.before
      then coordinator.Coordinator.fail_triple self
      else ok self
  else coordinator.Coordinator.fail_triple self

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::advance]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.advance
  (self : coordinator.Coordinator) (cur : coordinator.Current) :
  Result coordinator.Coordinator
  := do
  let b ← coordinator.Current.all_replied cur
  if b
  then
    let slots ← coordinator.Current.slots cur self.kd
    let cur1 ← coordinator.Current.deliver cur slots
    let i ← self.counts.rounds + 1#usize
    let b1 ← Array.index_usize cur1.done 0#usize
    if b1
    then
      let b2 ← Array.index_usize cur1.done 1#usize
      if b2
      then
        let b3 ← Array.index_usize cur1.done 2#usize
        if b3
        then
          coordinator.Coordinator.end_session
            { self with counts := { self.counts with rounds := i } } cur1
        else
          ok
            {
              self
                with
                current := (some cur1),
                counts := { self.counts with rounds := i }
            }
      else
        ok
          {
            self
              with
              current := (some cur1),
              counts := { self.counts with rounds := i }
          }
    else
      ok
        {
          self
            with
            current := (some cur1), counts := { self.counts with rounds := i }
        }
  else ok { self with current := (some cur) }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_reply]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.take_reply
  (self : coordinator.Coordinator) (cur : coordinator.Current) (m : Std.Usize)
  (r : link.Reply) :
  Result coordinator.Coordinator
  := do
  let party1 ← Array.index_usize cur.session.roles m
  let (admitted, cur1) ← coordinator.Current.admit cur m r
  let b ← core.result.Result.is_ok admitted
  let (self1, r1) ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref r.report
      let self2 ← coordinator.Coordinator.file self party1 s
      ok (self2, r)
    else ok (self, r)
  let b1 := core.option.Option.is_some r1.signature
  if b1
  then
    let (b2, self2) ← coordinator.Coordinator.signs self1 r1.signature
    if b2
    then ok self2
    else coordinator.Coordinator.refused self2 party1 Abort.Verify
  else
    match admitted with
    | core.result.Result.Ok _ =>
      let a ← Array.update cur1.replay m false
      massert (m < 3#usize)
      let (o, index_mut_back) ← Array.index_mut_usize cur1.replies m
      let a1 := index_mut_back o
      let a2 ← Array.update a1 m (some r1)
      coordinator.Coordinator.advance self1
        { cur1 with replies := a2, replay := a }
    | core.result.Result.Err e =>
      coordinator.Coordinator.refused self1 party1 e

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_named]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.take_named
  (self : coordinator.Coordinator) (party1 : Std.Usize)
  (reply : core.result.Result (alloc.vec.Vec Std.U8) link.Stop) :
  Result (Bool × coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.current
  match o with
  | none => ok (false, { self with current := o1 })
  | some c =>
    let m ← coordinator.Current.place_of c party1
    if m = 3#usize
    then ok (false, { self with current := o })
    else
      let b ← Array.index_usize c.asked m
      if b
      then
        let answer ← coordinator.read_answer reply
        let a ← coordinator.named answer
        let a1 ← Array.index_usize c.sent m
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a1
        if b1
        then ok (false, { self with current := o })
        else
          let (_, index_mut_back) ← Array.index_mut_usize c.asked m
          match answer with
          | core.result.Result.Ok r =>
            let a2 := index_mut_back false
            let self1 ←
              coordinator.Coordinator.take_reply { self with current := o1 }
                { c with asked := a2 } m r
            ok (true, self1)
          | core.result.Result.Err stop =>
            let a2 := index_mut_back false
            let self1 ←
              coordinator.Coordinator.take_refusal { self with current := o1 }
                { c with asked := a2 } m stop.reason
            ok (true, self1)
      else ok (false, { self with current := o })

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.take
  (self : coordinator.Coordinator) (party1 : Std.Usize)
  (request : Slice Std.U8)
  (reply : core.result.Result (alloc.vec.Vec Std.U8) Abort) :
  Result (Bool × coordinator.Coordinator)
  := do
  let digest ← link.answers self.kd request
  let named ←
    match reply with
    | core.result.Result.Ok bytes1 => ok (core.result.Result.Ok bytes1)
    | core.result.Result.Err reason =>
      ok (core.result.Result.Err ({ reason, answers := digest } : link.Stop))
  coordinator.Coordinator.take_named self party1 named

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::file_cookie]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.file_cookie
  (self : coordinator.Coordinator) (party1 : Std.Usize) (fact : link.Fact)
  (cookie : Array Std.U8 32#usize) :
  Result coordinator.Coordinator
  := do
  if party1 < params.PARTIES
  then
    let b ← link.Fact.well_formed fact
    if b
    then
      let («at», self1) ← coordinator.Coordinator.holding self fact
      let (h, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Holding) self1.jars «at»
      let a ← Array.update h.cookie party1 (some cookie)
      let v := index_mut_back { h with cookie := a }
      ok { self1 with jars := v }
    else ok self
  else ok self

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::drop_between]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.drop_between
  (self : coordinator.Coordinator) (i : Std.Usize) (party1 : Std.Usize)
  (y : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let (h, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      coordinator.Holding) self.jars i
  let (a, index_mut_back1) ← Array.index_mut_usize h.from party1
  let a1 ← Array.update a y none
  let a2 := index_mut_back1 a1
  let v := index_mut_back { h with «from» := a2 }
  let (h1, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      coordinator.Holding) v i
  let (a3, index_mut_back3) ← Array.index_mut_usize h1.from y
  let a4 ← Array.update a3 party1 none
  let a5 := index_mut_back3 a4
  let v1 := index_mut_back2 { h1 with «from» := a5 }
  ok { self with jars := v1 }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::drop_replaced]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.drop_replaced_loop.body
  (i : Std.Usize) (party1 : Std.Usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some y =>
    if x = party1
    then
      let self1 ← coordinator.Coordinator.drop_between self i party1 y
      ok (cont (iter1, self1))
    else
      if x = y
      then
        let self1 ← coordinator.Coordinator.drop_between self i party1 y
        ok (cont (iter1, self1))
      else ok (cont (iter1, self))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::drop_replaced]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.drop_replaced_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (i : Std.Usize) (party1 : Std.Usize) (x : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.drop_replaced_loop.body i
      party1 x iter1 self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::drop_replaced]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.drop_replaced
  (self : coordinator.Coordinator) (i : Std.Usize) (party1 : Std.Usize)
  (x : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let self1 ←
    coordinator.Coordinator.drop_replaced_loop
      { start := 0#usize, «end» := params.PARTIES } self i party1 x
  if x = party1
  then
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) self1.jars i
    let a ← Array.update h.cookie party1 none
    let v := index_mut_back { h with cookie := a }
    ok { self1 with jars := v }
  else ok self1

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::ask_again]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.ask_again
  (self : coordinator.Coordinator) (party1 : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let (o, o1) := core.option.Option.take self.current
  match o with
  | none => ok { self with current := o1 }
  | some c =>
    let m ← coordinator.Current.place_of c party1
    if m < 3#usize
    then
      let a ← Array.update c.asked m false
      ok { self with current := (some { c with asked := a }) }
    else ok { self with current := o }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_draw]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.take_draw_loop.body
  (party1 : Std.Usize) (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← coordinator.Coordinator.drop_replaced self i party1 x
    ok (cont (iter1, self1))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_draw]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.take_draw_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (party1 : Std.Usize) (x : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.take_draw_loop.body party1 x
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::take_draw]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.take_draw
  (self : coordinator.Coordinator) (party1 : Std.Usize) (x : Std.Usize)
  (draw : Std.U8) :
  Result (Bool × coordinator.Coordinator)
  := do
  if draw >= params.DRAWS
  then ok (false, self)
  else
    let a ← Array.index_usize self.draws party1
    let i ← Array.index_usize a x
    if draw <= i
    then ok (false, self)
    else
      let (a1, index_mut_back) ← Array.index_mut_usize self.draws party1
      let a2 ← Array.update a1 x draw
      let i1 := alloc.vec.Vec.len self.jars
      let a3 := index_mut_back a2
      let self1 ←
        coordinator.Coordinator.take_draw_loop
          { start := 0#usize, «end» := i1 } { self with draws := a3 } party1 x
      let self2 ← coordinator.Coordinator.ask_again self1 party1
      let roles ← coordinator.Coordinator.roles self2
      let b ← coordinator.member roles party1
      if b
      then let b1 ← coordinator.member roles x
           ok (b1, self2)
      else ok (false, self2)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::rekeyed]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.rekeyed_loop.body
  (party1 : Std.Usize) (draws : Array Std.U8 4#usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (touched : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × Bool) (coordinator.Coordinator × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, touched))
  | some x =>
    let i ← Array.index_usize draws x
    let (b, self1) ← coordinator.Coordinator.take_draw self party1 x i
    if b
    then ok (cont (iter1, self1, true))
    else ok (cont (iter1, self1, touched))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::rekeyed]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.rekeyed_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (party1 : Std.Usize) (draws : Array Std.U8 4#usize) (touched : Bool) :
  Result (coordinator.Coordinator × Bool)
  := do
  loop
    (fun (iter1, self1, touched1) => coordinator.Coordinator.rekeyed_loop.body
      party1 draws iter1 self1 touched1)
    (iter, self, touched)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::rekeyed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.rekeyed
  (self : coordinator.Coordinator) (party1 : Std.Usize)
  (draws : Array Std.U8 4#usize) :
  Result coordinator.Coordinator
  := do
  if party1 >= params.PARTIES
  then ok self
  else
    let b ←
      core.cmp.PartialEq.ne.trait_default
        coordinator.Status.Insts.CoreCmpPartialEqStatus self.status
        coordinator.Status.Going
    if b
    then ok self
    else
      let (self1, touched) ←
        coordinator.Coordinator.rekeyed_loop
          { start := 0#usize, «end» := params.PARTIES } self party1 draws false
      if touched
      then
        if self1.sessions_in_triple > 0#usize
        then coordinator.Coordinator.fail_triple self1
        else ok self1
      else ok self1

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::with_sessions]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.with_sessions
  (self : coordinator.Coordinator) (sessions : Std.Usize) :
  Result coordinator.Coordinator
  := do
  ok { self with sessions_cap := sessions }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::with_passes]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.with_passes
  (self : coordinator.Coordinator) (passes : Std.Usize) :
  Result coordinator.Coordinator
  := do
  ok { self with passes }

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::counts]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.impl.counts
  (self : coordinator.Coordinator) : Result coordinator.Counts := do
  ok self.counts

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::cookies_of]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.cookies_of_loop.body
  (v : alloc.vec.Vec coordinator.Holding) (party1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec link.Fact) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Fact)) (alloc.vec.Vec link.Fact))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) v i
    let o1 ← Array.index_usize h.cookie party1
    let b := core.option.Option.is_some o1
    if b
    then
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Holding) v i
      let f ← link.Fact.Insts.CoreCloneClone.clone h1.fact
      let out1 ← alloc.vec.Vec.push out f
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::cookies_of]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.cookies_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Holding) (party1 : Std.Usize)
  (out : alloc.vec.Vec link.Fact) :
  Result (alloc.vec.Vec link.Fact)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.cookies_of_loop.body v party1
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::cookies_of]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.cookies_of
  (self : coordinator.Coordinator) (party1 : Std.Usize) :
  Result (alloc.vec.Vec link.Fact)
  := do
  if party1 < params.PARTIES
  then
    let i := alloc.vec.Vec.len self.jars
    coordinator.Coordinator.cookies_of_loop { start := 0#usize, «end» := i }
      self.jars party1 (alloc.vec.Vec.new link.Fact)
  else ok (alloc.vec.Vec.new link.Fact)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_of]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_of_loop.body
  (v : alloc.vec.Vec coordinator.Holding) (party1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec link.Fact) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Fact)) (alloc.vec.Vec link.Fact))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Holding) v i
    let b ← coordinator.in_jar h party1
    if b
    then
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Holding) v i
      let f ← link.Fact.Insts.CoreCloneClone.clone h1.fact
      let out1 ← alloc.vec.Vec.push out f
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_of]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.facts_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Holding) (party1 : Std.Usize)
  (out : alloc.vec.Vec link.Fact) :
  Result (alloc.vec.Vec link.Fact)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.facts_of_loop.body v party1
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::facts_of]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.facts_of
  (self : coordinator.Coordinator) (party1 : Std.Usize) :
  Result (alloc.vec.Vec link.Fact)
  := do
  if party1 < params.PARTIES
  then
    let i := alloc.vec.Vec.len self.jars
    coordinator.Coordinator.facts_of_loop { start := 0#usize, «end» := i }
      self.jars party1 (alloc.vec.Vec.new link.Fact)
  else ok (alloc.vec.Vec.new link.Fact)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::refusals]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.impl.refusals
  (self : coordinator.Coordinator) : Result (Slice (Std.Usize × Abort)) := do
  ok (alloc.vec.Vec.deref self.refusals)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::failed]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.impl.failed
  (self : coordinator.Coordinator) :
  Result (Slice (Array Std.Usize 3#usize))
  := do
  ok (alloc.vec.Vec.deref self.failed)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::open]: loop body 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.coordinator.Coordinator.open_loop.body
  (cur : coordinator.Current) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let b ← Array.index_usize cur.asked m
    if b
    then
      let i ← Array.index_usize cur.session.roles m
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::open]: loop 0:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.coordinator.Coordinator.open_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (cur : coordinator.Current) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.open_loop.body cur iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::open]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.open
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.Usize) := do
  match self.current with
  | none => ok (alloc.vec.Vec.new Std.Usize)
  | some cur =>
    coordinator.Coordinator.open_loop { start := 0#usize, «end» := 3#usize }
      (alloc.vec.Vec.new Std.Usize) cur

/-- [nunatak_stateless::coordinator::{nunatak_stateless::coordinator::Coordinator}::signer]:
    Source: 'nunatak-stateless/src/coordinator.rs' -/
def _root_.nunatak_stateless.coordinator.Coordinator.signer
  (self : coordinator.Coordinator) :
  Result (Option (Array Std.Usize 3#usize))
  := do
  match self.status with
  | coordinator.Status.Going => ok none
  | coordinator.Status.Signed _ =>
    let a ← coordinator.Coordinator.roles self
    ok (some a)
  | coordinator.Status.Failed => ok none

end nunatak_stateless
