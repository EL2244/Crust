-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.CoordinatorRelay
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Guard
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Identify
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Open
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Shamir
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::open::append]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.append
  {F : Type} (fieldScalarInst : field.Scalar F)
  (out : secret.Secret (alloc.vec.Vec F)) (bytes : Slice Std.U8) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let v ← wire.read_values fieldScalarInst bytes
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let s := alloc.vec.Vec.deref v1
  secret.SecretVec.extend_from_slice fieldScalarInst.zeroizeDefaultIsZeroesInst
    out s

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::link::Link}::spread_rows]: loop body 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let s ← link.received.Received.direct received i k
    let rows1 ← open.append fieldScalarInst rows s
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::link::Link}::spread_rows]: loop 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (received : link.received.Received)
  (i : Std.Usize) (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) =>
      link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0.body
      fieldScalarInst received i iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::link::Link}::spread_rows]: loop body 1:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let s ← link.received.Received.direct received i k
    let rows1 ← open.append fieldScalarInst rows s
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::link::Link}::spread_rows]: loop 1:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (received : link.received.Received)
  (i : Std.Usize) (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) =>
      link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop1.body
      fieldScalarInst received i iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::link::Link}::spread_rows]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows
  {F : Type} (fieldScalarInst : field.Scalar F) (self : link.Link)
  (received : link.received.Received) (i : Std.Usize) (own : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let rows ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
  let rows1 ←
    link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0
      fieldScalarInst { start := 0#usize, «end» := self.place } received i rows
  let i1 ← link.Link.party self
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let s1 ← shamir.symbols fieldScalarInst own s q.f
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) s1
  let s2 := alloc.vec.Vec.deref v
  let rows2 ←
    secret.SecretVec.extend_from_slice
      fieldScalarInst.zeroizeDefaultIsZeroesInst rows1 s2
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let i2 := alloc.vec.Vec.len q1.old
  let i3 ← i2 - 1#usize
  link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop1
    fieldScalarInst { start := self.place, «end» := i3 } received i rows2

/-- [moulin_majority_full::open::Opener::meet]:
    Source: 'moulin/majority-full/src/open.rs' -/
@[trait_default]
def _root_.moulin_majority_full.open.Opener.meet.default
  {Self : Type} {F : Type} (fieldScalarInst : field.Scalar F) (self : Self)
  (_listed : Slice F) (_values : Slice F) :
  Result ((core.result.Result Unit End) × Self)
  := do
  ok (core.result.Result.Ok (), self)

/-- [moulin_majority_full::open::Opener::misfits]:
    Source: 'moulin/majority-full/src/open.rs' -/
@[trait_default]
def _root_.moulin_majority_full.open.Opener.misfits.default
  {Self : Type} {F : Type} (OpensInst : open.Opens F) (self : Self)
  (_rows : Slice F) (_first : Std.Usize) :
  Result Self
  := do
  ok self

/-- Trait implementation: [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::link::Link}]
    Source: 'moulin/majority-full/src/open.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullOpenOpener : open.Opener link.Link := {
  prepRunningInst := link.Link.Insts.Moulin_majority_fullPrepRunning
  spread_rows := fun {F : Type} (fieldScalarInst : field.Scalar F) =>
    link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows fieldScalarInst
  misfits := fun {F : Type} (OpensInst : open.Opens F) =>
    open.Opener.misfits.default OpensInst
  meet := fun {F : Type} (fieldScalarInst : field.Scalar F) =>
    open.Opener.meet.default fieldScalarInst
}

/-- [moulin_majority_full::open::differs]: loop body 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.open.differs_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (b : Slice F)
  (iter : core.ops.range.Range Std.Usize) (differ : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some k =>
    if differ
    then ok (cont (iter1, true))
    else
      let t ← Slice.index_usize a k
      let t1 ← Slice.index_usize b k
      let b1 ← fieldScalarInst.corecmpPartialEqInst.ne t t1
      if b1
      then ok (cont (iter1, true))
      else ok (cont (iter1, false))

/-- [moulin_majority_full::open::differs]: loop 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.open.differs_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (a : Slice F) (b : Slice F)
  (differ : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, differ1) => open.differs_loop.body fieldScalarInst a b iter1
      differ1)
    (iter, differ)

/-- [moulin_majority_full::open::differs]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.differs
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (b : Slice F)
  (first : Std.Usize) (length : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len a
  let i1 ← i - first
  let end_a ← if i1 < length
              then ok (Slice.len a)
              else first + length
  let i2 := Slice.len b
  let i3 ← i2 - first
  let end_b ← if i3 < length
              then ok (Slice.len b)
              else first + length
  open.differs_loop fieldScalarInst { start := first, «end» := end_a } a b
    (end_a != end_b)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::meet]: loop body 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.meet_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (listed : Slice F)
  (due : secret.Secret (alloc.vec.Vec F)) (length : Std.Usize)
  (identified : alloc.vec.Vec Std.Usize) (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  let i ← length * place
  let i1 := Slice.len listed
  if i < i1
  then
    let i2 ← length * place
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) due
    let i3 := alloc.vec.Vec.len v
    if i2 < i3
    then
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) due
      let s := alloc.vec.Vec.deref v1
      let i4 ← length * place
      let b ← open.differs fieldScalarInst listed s i4 length
      let identified1 ←
        if b
        then alloc.vec.Vec.push identified place
        else ok identified
      let place1 ← place + 1#usize
      ok (cont (identified1, place1))
    else ok (done identified)
  else ok (done identified)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::meet]: loop 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.meet_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (listed : Slice F)
  (due : secret.Secret (alloc.vec.Vec F)) (length : Std.Usize)
  (identified : alloc.vec.Vec Std.Usize) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (identified1, place1) =>
      coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.meet_loop.body
      fieldScalarInst listed due length identified1 place1)
    (identified, place)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::meet]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.meet
  {F : Type} (fieldScalarInst : field.Scalar F) (self : coordinator.Relay)
  (listed : Slice F) (values : Slice F) :
  Result ((core.result.Result Unit End) × coordinator.Relay)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let s := alloc.vec.Vec.deref q.old
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let due ← shamir.symbols fieldScalarInst values s q1.f
  let i := Slice.len values
  let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let length ← shamir.groups i q2.f
  let identified ←
    coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.meet_loop
      fieldScalarInst listed due length (alloc.vec.Vec.new Std.Usize) 0#usize
  let s1 := alloc.vec.Vec.deref identified
  let self1 ← coordinator.Relay.name self s1
  let b ← alloc.vec.Vec.is_empty Global identified
  let b1 ← holds Test.OpenedDegree b
  if b1
  then ok (core.result.Result.Ok (), self1)
  else ok (core.result.Result.Err End.BadMessage, self1)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::misfits]: loop body 1:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0_loop0.body
  {F : Type} (rows : Slice F) (length : Std.Usize) (column : alloc.vec.Vec F)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × Std.Usize) (alloc.vec.Vec F))
  := do
  let i := Slice.len rows
  if «at» < i
  then
    let t ← Slice.index_usize rows «at»
    let column1 ← alloc.vec.Vec.push column t
    let at1 ← «at» + length
    ok (cont (column1, at1))
  else ok (done column)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::misfits]: loop 1:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0_loop0
  {F : Type} (rows : Slice F) (length : Std.Usize) (column : alloc.vec.Vec F)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (column1, at1) =>
      coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0_loop0.body
      rows length column1 at1)
    (column, «at»)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::misfits]: loop body 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0.body
  {F : Type} (OpensInst : open.Opens F) (rows : Slice F)
  (parties : alloc.vec.Vec Std.U8) (fit : shamir.Fit F) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec identify.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    identify.Column)) (alloc.vec.Vec identify.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let i := alloc.vec.Vec.len parties
    let column := alloc.vec.Vec.with_capacity F i
    let column1 ←
      coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0_loop0
        rows length column k
    let s := alloc.vec.Vec.deref column1
    let o1 ← shamir.Fit.open OpensInst.fieldScalarInst fit s
    let b := core.option.Option.is_none o1
    if b
    then
      let c ← OpensInst.column column1
      let values1 ← alloc.vec.Vec.push values c
      ok (cont (iter1, values1))
    else ok (cont (iter1, values))

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::misfits]: loop 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0
  {F : Type} (OpensInst : open.Opens F) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice F) (parties : alloc.vec.Vec Std.U8) (fit : shamir.Fit F)
  (length : Std.Usize) (values : alloc.vec.Vec identify.Column) :
  Result (alloc.vec.Vec identify.Column)
  := do
  loop
    (fun (iter1, values1) =>
      coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0.body
      OpensInst rows parties fit length iter1 values1)
    (iter, values)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::misfits]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits
  {F : Type} (OpensInst : open.Opens F) (self : coordinator.Relay)
  (rows : Slice F) (first : Std.Usize) :
  Result coordinator.Relay
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let parties ← quorum.Quorum.points q quorum.Side.Old
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let s := alloc.vec.Vec.deref parties
  let fit ← shamir.Fit.at_zero OpensInst.fieldScalarInst s q1.f
  let i := Slice.len rows
  let i1 := alloc.vec.Vec.len parties
  let length ← i / i1
  let values ←
    coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits_loop0
      OpensInst { start := first, «end» := length } rows parties fit length
      (alloc.vec.Vec.new identify.Column)
  coordinator.Relay.misfit self { parties, degree := q1.f, values }

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::spread_rows]: loop body 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let v ← Slice.index_usize held k
    let s := alloc.vec.Vec.deref v
    let rows1 ← open.append fieldScalarInst rows s
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::spread_rows]: loop 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice (alloc.vec.Vec Std.U8))
  (rows : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) =>
      coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop.body
      fieldScalarInst held iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}::spread_rows]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.spread_rows
  {F : Type} (fieldScalarInst : field.Scalar F) (self : coordinator.Relay)
  (received : link.received.Received) (i : Std.Usize) (s : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let held ← link.received.Received.impl.held received i
  let rows ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
  let i1 := Slice.len held
  coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop
    fieldScalarInst { start := 0#usize, «end» := i1 } held rows

/-- Trait implementation: [moulin_majority_full::open::{impl moulin_majority_full::open::Opener for moulin_majority_full::coordinator::Relay}]
    Source: 'moulin/majority-full/src/open.rs' -/
@[reducible]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullOpenOpener : open.Opener
  coordinator.Relay := {
  prepRunningInst := coordinator.Relay.Insts.Moulin_majority_fullPrepRunning
  spread_rows := fun {F : Type} (fieldScalarInst : field.Scalar F) =>
    coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.spread_rows
    fieldScalarInst
  misfits := fun {F : Type} (OpensInst : open.Opens F) =>
    coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.misfits OpensInst
  meet := fun {F : Type} (fieldScalarInst : field.Scalar F) =>
    coordinator.Relay.Insts.Moulin_majority_fullOpenOpener.meet fieldScalarInst
}

/-- [moulin_majority_full::open::{moulin_majority_full::open::Symbols<F>}::opened]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.Symbols.opened
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (self : open.Symbols F) (role : O) (listed : secret.Secret (alloc.vec.Vec F))
  :
  Result ((core.result.Result (alloc.vec.Vec F) End) × O)
  := do
  let a ← OpenerInst.prepRunningInst.quorum role
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) listed
  let s := alloc.vec.Vec.deref v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) self.values
  let s1 := alloc.vec.Vec.deref v1
  let (r, role1) ← OpenerInst.meet OpensInst.fieldScalarInst role s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
    let s2 := alloc.vec.Vec.deref q.old
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
    let f ← shamir.Fit.coefficients OpensInst.fieldScalarInst s2 q1.f
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) listed
    let s3 := alloc.vec.Vec.deref v2
    let (values, misfit) ← shamir.Fit.read OpensInst.fieldScalarInst f s3
    let b := core.option.Option.is_none misfit
    let r1 ← check Test.OpenedDegree b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let values1 ← alloc.vec.Vec.truncate Global values self.count
      ok (core.result.Result.Ok values1, role1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame End) residual
      ok (r2, role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec F) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::open::vector_of]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.vector_of
  (received : link.received.Received) (quorum1 : quorum.Quorum) (i : Std.Usize)
  (vector : Std.Usize) (place : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let f ← link.received.Received.field received i
  let form ← wire.Field.entry_of f quorum1 place
  let s ← link.received.Received.entry received i place
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      wire.Vector) form { «end» := vector }
  let i1 ← wire.len s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := i1 }
  let v ← Slice.index_usize form vector
  let i2 ← wire.Vector.len v
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s2 { «end» := i2 }

/-- [moulin_majority_full::open::append_entry]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.append_entry
  {F : Type} (fieldScalarInst : field.Scalar F)
  (out : secret.Secret (alloc.vec.Vec F)) (received : link.received.Received)
  (quorum1 : quorum.Quorum) (i : Std.Usize) (vector : Std.Usize)
  (place : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let s ← open.vector_of received quorum1 i vector place
  open.append fieldScalarInst out s

/-- [moulin_majority_full::open::rows_at]: loop body 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.open.rows_at_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (quorum1 : quorum.Quorum) (i : Std.Usize)
  (vector : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place =>
    let out1 ←
      open.append_entry fieldScalarInst out received quorum1 i vector place
    ok (cont (iter1, out1))

/-- [moulin_majority_full::open::rows_at]: loop 0:
    Source: 'moulin/majority-full/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.open.rows_at_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (received : link.received.Received)
  (quorum1 : quorum.Quorum) (i : Std.Usize) (vector : Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => open.rows_at_loop.body fieldScalarInst received
      quorum1 i vector iter1 out1)
    (iter, out)

/-- [moulin_majority_full::open::rows_at]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.rows_at
  {F : Type} (fieldScalarInst : field.Scalar F)
  (received : link.received.Received) (quorum1 : quorum.Quorum) (i : Std.Usize)
  (vector : Std.Usize) (places : core.ops.range.Range Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
  open.rows_at_loop fieldScalarInst places received quorum1 i vector out

/-- [moulin_majority_full::open::{moulin_majority_full::open::Symbols<F>}::open_at]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.Symbols.open_at
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (self : open.Symbols F) (role : O) (received : link.received.Received)
  (i : Std.Usize) (vector : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) End) × O)
  := do
  let a ← OpenerInst.prepRunningInst.quorum role
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let a1 ← OpenerInst.prepRunningInst.quorum role
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a1
  let r ← quorum.Quorum.places q1 quorum.Side.Old
  let listed ← open.rows_at OpensInst.fieldScalarInst received q i vector r
  open.Symbols.opened OpensInst OpenerInst self role listed

/-- [moulin_majority_full::open::{moulin_majority_full::open::Symbols<F>}::entry]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.Symbols.entry
  {F : Type} (OpensInst : open.Opens F) (self : open.Symbols F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) self.values
  let s := alloc.vec.Vec.deref v
  wire.write_values OpensInst.fieldScalarInst s

/-- [moulin_majority_full::open::fitted]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.fitted
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (role : O) (rows : Slice F) :
  Result ((core.result.Result (secret.Secret (alloc.vec.Vec F)) End) × O)
  := do
  let a ← OpenerInst.prepRunningInst.quorum role
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let v ← quorum.Quorum.points q quorum.Side.Old
  let s := alloc.vec.Vec.deref v
  let a1 ← OpenerInst.prepRunningInst.quorum role
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a1
  let fit ← shamir.Fit.at_zero OpensInst.fieldScalarInst s q1.f
  let (values, misfit) ← shamir.Fit.read OpensInst.fieldScalarInst fit rows
  let values1 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let role1 ←
    match misfit with
    | none => ok role
    | some first => OpenerInst.misfits OpensInst role rows first
  let b := core.option.Option.is_none misfit
  let r ← check Test.OpenedDegree b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← OpenerInst.prepRunningInst.link role1
    let b1 := core.option.Option.is_some o
    if b1
    then
      let s1 ← core.hint.black_box rows
      let (again, misfit1) ← shamir.Fit.read OpensInst.fieldScalarInst fit s1
      let s2 ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) again
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) s2
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) values1
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq
          OpensInst.fieldScalarInst.corecmpPartialEqInst v1 v2
      let b3 ← if b2
               then ok (core.option.Option.is_none misfit1)
               else ok false
      guard.hold b3
      ok (core.result.Result.Ok values1, role1)
    else ok (core.result.Result.Ok values1, role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (secret.Secret (alloc.vec.Vec F)) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::open::spread]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.spread
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (role : O) («name» : wire.Name) (points : secret.Secret (alloc.vec.Vec F))
  (count : Std.Usize) :
  Result ((core.result.Result (open.Symbols F) End) × O)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) points
  let s := alloc.vec.Vec.deref v
  let v1 ← wire.write_values OpensInst.fieldScalarInst s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v2 ← wire.Vector.of OpensInst.fieldScalarInst count
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array wire.Vector
      1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let f ← wire.Field.of (wire.Route.Spread «name») ret1
  let y2 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  let ret2 := alloc.slice.Slice.into_vec y2
  let (r, role1) ← OpenerInst.prepRunningInst.carry role ret2 ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) points
    let s1 := alloc.vec.Vec.deref v3
    let rows ←
      OpenerInst.spread_rows OpensInst.fieldScalarInst role1 val 0#usize s1
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
    let s2 := alloc.vec.Vec.deref v4
    let (r1, role2) ← open.fitted OpensInst OpenerInst role1 s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok { values := val1, count }, role2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (open.Symbols F) (core.convert.FromSame End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (open.Symbols F) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::open::symbol_form]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.symbol_form
  {F : Type} (fieldScalarInst : field.Scalar F) (quorum1 : quorum.Quorum)
  (count : Std.Usize) :
  Result wire.Vector
  := do
  let i ← shamir.groups count quorum1.f
  wire.Vector.of fieldScalarInst i

/-- [moulin_majority_full::open::spread_and_list]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.spread_and_list
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (role : O) (a : Array wire.Name 2#usize)
  (points : secret.Secret (alloc.vec.Vec F)) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) End) × O)
  := do
  let spreading ← Array.index_usize a 0#usize
  let listing ← Array.index_usize a 1#usize
  let (r, role1) ← open.spread OpensInst OpenerInst role spreading points count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 ← OpenerInst.prepRunningInst.quorum role1
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a1
    let v ← open.symbol_form OpensInst.fieldScalarInst q count
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array wire.Vector
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let field1 ← wire.Field.of (wire.Route.Echo listing) ret
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ field1 ] : Array
        wire.Field 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    let v1 ← open.Symbols.entry OpensInst val
    let y2 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret2 := alloc.slice.Slice.into_vec y2
    let (r1, role2) ← OpenerInst.prepRunningInst.carry role1 ret1 ret2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      open.Symbols.open_at OpensInst OpenerInst val role2 val1 0#usize 0#usize
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec F) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opens for moulin_majority_full::field::Fp}::column]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullOpenOpens.column
  (points : alloc.vec.Vec field.Fp) : Result identify.Column := do
  ok (identify.Column.P points)

/-- Trait implementation: [moulin_majority_full::open::{impl moulin_majority_full::open::Opens for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/open.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullOpenOpens : open.Opens field.Fp := {
  fieldScalarInst := field.Fp.Insts.Moulin_majority_fullFieldScalar
  column := field.Fp.Insts.Moulin_majority_fullOpenOpens.column
}

/-- [moulin_majority_full::open::listed]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.listed
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (role : O) (received : link.received.Received) (i : Std.Usize)
  (vector : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) End) × O)
  := do
  let a ← OpenerInst.prepRunningInst.quorum role
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let a1 ← OpenerInst.prepRunningInst.quorum role
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a1
  let r ← quorum.Quorum.places q1 quorum.Side.Old
  let rows ← open.rows_at OpensInst.fieldScalarInst received q i vector r
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) rows
  let s := alloc.vec.Vec.deref v
  let (r1, role1) ← open.fitted OpensInst OpenerInst role s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) val
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      alloc.slice.Slice.to_vec
        OpensInst.fieldScalarInst.coremarkerCopyInst.cloneInst s1
    ok (core.result.Result.Ok v2, role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec F) (core.convert.FromSame End) residual
    ok (r2, role1)

/-- [moulin_majority_full::open::list_named]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.list_named
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (role : O) («name» : wire.Name) (more : alloc.vec.Vec Std.U8)
  (points : secret.Secret (alloc.vec.Vec F)) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) End) × O)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      OpensInst.fieldScalarInst.zeroizeDefaultIsZeroesInst) points
  let s := alloc.vec.Vec.deref v
  let v1 ← wire.write_values OpensInst.fieldScalarInst s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  core.mem.drop points
  let v2 ← wire.Vector.of OpensInst.fieldScalarInst count
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array wire.Vector
      1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let f ← wire.Field.of (wire.Route.Echo «name») ret1
  let field1 ← wire.Field.named_after f more
  let y2 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ field1 ] : Array wire.Field
      1#usize))
  let ret2 := alloc.slice.Slice.into_vec y2
  let (r, role1) ← OpenerInst.prepRunningInst.carry role ret2 ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    open.listed OpensInst OpenerInst role1 val 0#usize 0#usize
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec F) (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::open::list]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.open.list
  {F : Type} {O : Type} (OpensInst : open.Opens F) (OpenerInst : open.Opener O)
  (role : O) («name» : wire.Name) (points : secret.Secret (alloc.vec.Vec F))
  (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) End) × O)
  := do
  open.list_named OpensInst OpenerInst role «name» (alloc.vec.Vec.new Std.U8)
    points count

/-- [moulin_majority_full::open::{impl moulin_majority_full::open::Opens for moulin_majority_full::field::Fq}::column]:
    Source: 'moulin/majority-full/src/open.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullOpenOpens.column
  (points : alloc.vec.Vec field.Fq) : Result identify.Column := do
  ok (identify.Column.Q points)

/-- Trait implementation: [moulin_majority_full::open::{impl moulin_majority_full::open::Opens for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/open.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullOpenOpens : open.Opens field.Fq := {
  fieldScalarInst := field.Fq.Insts.Moulin_majority_fullFieldScalar
  column := field.Fq.Insts.Moulin_majority_fullOpenOpens.column
}

end moulin_majority_full
