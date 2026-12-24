-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeHost.Types
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : rime.Ext]

/-- [rime::clear::{rime::clear::ClearSigner}::group]:
    Source: 'rime/src/clear.rs' -/
def _root_.rime.clear.ClearSigner.group
  (self : clear.ClearSigner) : Result group.Group := do
  ok self.c.g

/-- [rime::clear::{rime::clear::ClearSigner}::party]:
    Source: 'rime/src/clear.rs' -/
def _root_.rime.clear.ClearSigner.party (self : clear.ClearSigner) : Result Std.U16 := do
  ok self.share.i

/-- [rime::clear_link::{rime::clear_link::ClearSigner}::recover]:
    Source: 'rime/src/clear_link.rs' -/
def _root_.rime.clear_link.ClearSigner.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result clear_link.ClearSigner Abort)
  := do
  let r ← clear.ClearSigner.recover seed description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok { x := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      clear_link.ClearSigner (core.convert.FromSame Abort) residual

/-- [rime::clear_link::{rime::clear_link::ClearSigner}::group]:
    Source: 'rime/src/clear_link.rs' -/
def _root_.rime.clear_link.ClearSigner.group
  (self : clear_link.ClearSigner) : Result group.Group := do
  clear.ClearSigner.group self.x

/-- [rime::clear_link::{rime::clear_link::ClearSigner}::party]:
    Source: 'rime/src/clear_link.rs' -/
def _root_.rime.clear_link.ClearSigner.party
  (self : clear_link.ClearSigner) : Result Std.U16 := do
  clear.ClearSigner.party self.x

/-- [rime::host::head]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.head
  (gid : Array Std.U8 64#usize) (party : Std.U16) (step : host.Step)
  (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 114#u8, 101#u8, 112#u8, 108#u8, 121#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 party
  let step1 := read_discriminant step
  let i ← lift (IScalar.hcast .U16 step1)
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.part f3 request
  frame.Framed.public 64#usize f4

/-- [rime::clear_link::{rime::clear_link::ClearSigner}::head]:
    Source: 'rime/src/clear_link.rs' -/
def _root_.rime.clear_link.ClearSigner.head
  (self : clear_link.ClearSigner) (step : host.Step) (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let g ← clear_link.ClearSigner.group self
  let a ← group.Group.impl.gid g
  let i ← clear_link.ClearSigner.party self
  host.head a i step request

/-- [rime::host::{impl core::clone::Clone for rime::host::Step}::clone]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.Step.Insts.CoreCloneClone.clone
  (self : host.Step) : Result host.Step := do
  ok self

/-- Trait implementation: [rime::host::{impl core::clone::Clone for rime::host::Step}]
    Source: 'rime/src/host.rs' -/
@[reducible]
def _root_.rime.host.Step.Insts.CoreCloneClone : core.clone.Clone host.Step := {
  clone := host.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime::host::{impl core::marker::Copy for rime::host::Step}]
    Source: 'rime/src/host.rs' -/
@[reducible]
def _root_.rime.host.Step.Insts.CoreMarkerCopy : core.marker.Copy host.Step := {
  cloneInst := host.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [rime::host::{impl core::marker::StructuralPartialEq for rime::host::Step}]
    Source: 'rime/src/host.rs' -/
@[reducible]
def _root_.rime.host.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq host.Step := {
}

/-- [rime::host::{impl core::cmp::PartialEq<rime::host::Step> for rime::host::Step}::eq]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.Step.Insts.CoreCmpPartialEqStep.eq
  (self : host.Step) (other : host.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [rime::host::{impl core::cmp::PartialEq<rime::host::Step> for rime::host::Step}]
    Source: 'rime/src/host.rs' -/
@[reducible]
impl_def host.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq host.Step
  host.Step := {
  eq := host.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    host.Step.Insts.CoreCmpPartialEqStep
}

/-- [rime::host::{impl core::cmp::Eq for rime::host::Step}::assert_fields_are_eq]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : host.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [rime::host::{impl core::cmp::Eq for rime::host::Step}]
    Source: 'rime/src/host.rs' -/
@[reducible]
def _root_.rime.host.Step.Insts.CoreCmpEq : core.cmp.Eq host.Step := {
  partialEqInst := host.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := host.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime::host::under]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.under
  (head : Array Std.U8 64#usize) (reply : Slice Std.U8) : Result Bool := do
  let i := Slice.len reply
  if i > 64#usize
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := 64#usize }
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s head
  else ok false

/-- [rime::host::{rime::judge::OpenSession}::request_pair]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.OpenSession.request_pair
  (self : judge.OpenSession) (g : group.Group) (own : Std.U16)
  (reveal_request : Slice Std.U8) (own_value : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    judge.OpenSession)
  := do
  let made ← judge.OpenSession.pair_request self g own reveal_request own_value
  let b ← core.slice.Slice.is_empty own_value
  if b
  then
    let (made1, b1) ←
      match made with
      | core.result.Result.Ok _ => ok (made, false)
      | core.result.Result.Err a =>
        do
        let b2 : Bool ←
          match a with
          | Abort.Malformed => ok false
          | Abort.Coordinator => ok false
          | Abort.Party _ => ok false
          | Abort.Nobody => ok true
          | Abort.Refused => ok false
          | Abort.KeyCheck => ok false
        ok (made, b2)
    if b1
    then
      let i ← own - 1#u16
      let i1 ← 1#u16 <<< i
      let self1 ← judge.OpenSession.silent self i1
      ok (made1, self1)
    else ok (made1, self)
  else ok (made, self)

/-- [rime::host::{rime::params::Row}::threshold]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.Row.threshold (self : params.Row) : Result Std.U16 := do
  ok self.t

/-- [rime::host::{rime::params::Row}::parties]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.Row.parties (self : params.Row) : Result Std.U16 := do
  ok self.n

/-- [rime::host::{rime::params::Row}::options]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.Row.options
  (self : params.Row) : Result (params.Suite × Bool × Bool) := do
  ok (self.suite, self.bound, self.wanted)

/-- [rime::host::description_row]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.description_row
  (description : Slice Std.U8) :
  Result (core.result.Result params.Row Abort)
  := do
  let r ← describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val.row)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      params.Row (core.convert.FromSame Abort) residual

/-- [rime::host::{rime::keygen::KeyGen}::start_at]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.KeyGen.start_at
  (place : Std.U16) (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← keygen.KeyGen.start seed description fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (run, _) := val
    if run.i = place
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime::host::repair_key_for]:
    Source: 'rime/src/host.rs' -/
def _root_.rime.host.repair_key_for
  (gid : Array Std.U8 64#usize) (seed : Array Std.U8 32#usize)
  (description : Slice Std.U8) (confirmed : Slice Std.U8) (p : Std.U16) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← repair.repair_key seed description confirmed p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (shown, ek) := val
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 shown gid
    if b
    then ok (core.result.Result.Ok ek)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::link::framed]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.framed
  (head : Array Std.U8 64#usize) (value : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let value1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) value
  let s ← lift (Array.to_slice head)
  let s1 := alloc.vec.Vec.deref value1
  pack.join s s1

/-- [rime::link::alone]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.alone (j : Std.U16) : Result Std.U16 := do
  if j >= 1#u16
  then if j <= 16#u16
       then let i ← j - 1#u16
            1#u16 <<< i
       else ok 0#u16
  else ok 0#u16

/-- [rime::link::{rime::link::Asked}::new]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Asked.new
  (gid : Array Std.U8 64#usize) (l : Std.U16) (step : host.Step)
  (request : Slice Std.U8) :
  Result link.Asked
  := do
  let b ← core.slice.Slice.is_empty request
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 request
  let a ← host.head gid l step request
  ok { due := (¬ b), step, bytes := v, head := a }

/-- [rime::link::{rime::link::Asked}::held]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Asked.held
  (step : host.Step) (value : alloc.vec.Vec Std.U8) : Result link.Asked := do
  let a := Array.repeat 64#usize 0#u8
  ok { due := false, step, bytes := value, head := a }

/-- [rime::link::{rime::link::Asked}::answers]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Asked.answers
  (self : link.Asked) (reply : Slice Std.U8) : Result Bool := do
  if self.due
  then host.under self.head reply
  else ok false

/-- [rime::link::{rime::link::Asked}::fits]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Asked.fits
  (self : link.Asked) (reply : Slice Std.U8) : Result Bool := do
  let b ← core.slice.Slice.is_empty reply
  if b
  then ok true
  else link.Asked.answers self reply

/-- [rime::link::{rime::link::Asked}::value]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Asked.value
  (self : link.Asked) (reply : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if self.due
  then
    let i := Slice.len reply
    if i > 64#usize
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := 64#usize }
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
    else ok (alloc.vec.Vec.new Std.U8)
  else alloc.vec.CloneVec.clone core.clone.CloneU8 self.bytes

/-- [rime::link::set_of]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.set_of_loop.body
  (order : Slice Std.U16) (iter : core.ops.range.Range Std.Usize) (s : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let i ← Slice.index_usize order a
    let i1 ← link.alone i
    let s1 ← lift (s ||| i1)
    ok (cont (iter1, s1))

/-- [rime::link::set_of]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.set_of_loop
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.U16) (s : Std.U16)
  :
  Result Std.U16
  := do
  loop
    (fun (iter1, s1) => link.set_of_loop.body order iter1 s1)
    (iter, s)

/-- [rime::link::set_of]:
    Source: 'rime/src/link.rs' -/
@[reducible]
def _root_.rime.link.set_of
  (order : Slice Std.U16) (count : Std.Usize) : Result Std.U16 := do
  link.set_of_loop { start := 0#usize, «end» := count } order 0#u16

/-- [rime::link::put_part]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.put_part_loop.body
  (order : Slice Std.U16) (s : Std.U16) (inside : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize order a
    let b ← sets.has s i
    if b = inside
    then
      let i1 ← Slice.index_usize order a
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::link::put_part]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.put_part_loop
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.U16) (s : Std.U16)
  (inside : Bool) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => link.put_part_loop.body order s inside iter1 out1)
    (iter, out)

/-- [rime::link::put_part]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.put_part
  (order : Slice Std.U16) (s : Std.U16) (inside : Bool)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len order
  link.put_part_loop { start := 0#usize, «end» := i } order s inside out

/-- [rime::link::slot]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.slot (i : Std.U16) (mode : Std.U8) : Result Std.Usize := do
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← i1 - 1#usize
  let i3 ← 2#usize * i2
  let i4 ← lift (core.convert.num.FromUsizeU8.from mode)
  i3 + i4

/-- [rime::link::whole]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.whole
  (value : Slice Std.U8) (wanted1 : Bool) : Result (alloc.vec.Vec Std.U8) := do
  if wanted1
  then
    let i := Slice.len value
    if i = 64#usize
    then alloc.slice.Slice.to_vec core.clone.CloneU8 value
    else ok (alloc.vec.Vec.new Std.U8)
  else ok (alloc.vec.Vec.new Std.U8)

/-- [rime::link::{rime::link::Desk}::new]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.new
  (g : group.Group) (order : Slice Std.U16) :
  Result (core.result.Result link.Desk Abort)
  := do
  let n ← lift (core.convert.num.FromUsizeU16.from g.row.n)
  let i := Slice.len order
  if i != n
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i1 := Slice.len order
    let i2 ← link.set_of order i1
    let i3 ← g.row.n + 1#u16
    let i4 ← sets.place i2 i3
    if i4 != n
    then ok (core.result.Result.Err Abort.Refused)
    else
      let t ← lift (core.convert.num.FromUsizeU16.from g.row.t)
      let i5 ← 2#usize * n
      let handles ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) i5
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU16 order
      ok (core.result.Result.Ok
        {
          gid := g.gid,
          t,
          order := v,
          handles,
          gone := 0#u16,
          asked := (alloc.vec.Vec.new link.Asked),
          suspects := 0#u16
        })

/-- [rime::link::{rime::link::Desk}::order]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.impl.order (self : link.Desk) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.order)

/-- [rime::link::{rime::link::Desk}::signers]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.signers (self : link.Desk) : Result Std.U16 := do
  let s := alloc.vec.Vec.deref self.order
  link.set_of s self.t

/-- [rime::link::{rime::link::Desk}::offer_to]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.offer_to
  (self : link.Desk) (i : Std.U16) (mode : Std.U8)
  («name» : Array Std.U8 32#usize) (tail : Slice Std.U8) :
  Result link.Asked
  := do
  let i1 ← link.slot i mode
  let held ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.handles i1
  let b ← alloc.vec.Vec.is_empty Global held
  if b
  then
    let s ← lift (Array.to_slice «name»)
    let v ← pack.join s tail
    let s1 := alloc.vec.Vec.deref v
    link.Asked.new self.gid i host.Step.Offer s1
  else
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 held
    link.Asked.held host.Step.Offer v

/-- [rime::link::{rime::link::Desk}::offer]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.offer_loop.body
  (a : Array Std.U8 64#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (v2 : alloc.vec.Vec link.Asked) (i2 : Std.U16) (mode : Std.U8)
  (names : Slice (Array Std.U8 32#usize)) (tail : Slice Std.U8)
  (members : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (asked : alloc.vec.Vec link.Asked) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Asked)) (alloc.vec.Vec link.Asked))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done asked)
  | some m =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        members m
    let a1 ← Slice.index_usize names m
    let a2 ←
      link.Desk.offer_to
        {
          gid := a,
          t := i,
          order := v,
          handles := v1,
          gone := i1,
          asked := v2,
          suspects := i2
        } i3 mode a1 tail
    let asked1 ← alloc.vec.Vec.push asked a2
    ok (cont (iter1, asked1))

/-- [rime::link::{rime::link::Desk}::offer]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.offer_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i1 : Std.U16)
  (v2 : alloc.vec.Vec link.Asked) (i2 : Std.U16) (mode : Std.U8)
  (names : Slice (Array Std.U8 32#usize)) (tail : Slice Std.U8)
  (members : alloc.vec.Vec Std.U16) (asked : alloc.vec.Vec link.Asked) :
  Result (alloc.vec.Vec link.Asked)
  := do
  loop
    (fun (iter1, asked1) => link.Desk.offer_loop.body a i v v1 i1 v2 i2 mode
      names tail members iter1 asked1)
    (iter, asked)

/-- [rime::link::{rime::link::Desk}::offer]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.offer
  (self : link.Desk) (g : group.Group) (mode : Std.U8)
  (names : Slice (Array Std.U8 32#usize)) (tail : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × link.Desk)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i := Slice.len names
    if i != self.t
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let b1 ← alloc.vec.Vec.is_empty Global self.asked
      if b1
      then
        let i1 ← link.Desk.signers self
        let members ← sets.members i1
        let i2 := alloc.vec.Vec.len members
        let asked ←
          link.Desk.offer_loop { start := 0#usize, «end» := i2 } self.gid
            self.t self.order self.handles self.gone self.asked self.suspects
            mode names tail members (alloc.vec.Vec.new link.Asked)
        ok (core.result.Result.Ok (), { self with gone := 0#u16, asked })
      else ok (core.result.Result.Err Abort.Refused, self)

/-- [rime::link::{rime::link::Desk}::ask]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.ask_loop.body
  (self : link.Desk) (step : host.Step)
  (requests : Slice (alloc.vec.Vec Std.U8)) (members : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (asked : alloc.vec.Vec link.Asked) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Asked)) (link.Desk × (alloc.vec.Vec link.Asked)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, asked))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        members m
    let v ← Slice.index_usize requests m
    let s := alloc.vec.Vec.deref v
    let a ← link.Asked.new self.gid i step s
    let asked1 ← alloc.vec.Vec.push asked a
    ok (cont (iter1, asked1))

/-- [rime::link::{rime::link::Desk}::ask]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.ask_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.Desk) (step : host.Step)
  (requests : Slice (alloc.vec.Vec Std.U8)) (members : alloc.vec.Vec Std.U16)
  (asked : alloc.vec.Vec link.Asked) :
  Result (link.Desk × (alloc.vec.Vec link.Asked))
  := do
  loop
    (fun (iter1, asked1) => link.Desk.ask_loop.body self step requests members
      iter1 asked1)
    (iter, asked)

/-- [rime::link::{rime::link::Desk}::ask]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.ask
  (self : link.Desk) (step : host.Step)
  (requests : Slice (alloc.vec.Vec Std.U8)) :
  Result link.Desk
  := do
  let i ← link.Desk.signers self
  let members ← sets.members i
  let i1 := alloc.vec.Vec.len members
  let (self1, asked) ←
    link.Desk.ask_loop { start := 0#usize, «end» := i1 } self step requests
      members (alloc.vec.Vec.new link.Asked)
  ok { self1 with asked }

/-- [rime::link::{rime::link::Desk}::rest]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.rest (self : link.Desk) : Result link.Desk := do
  ok { self with asked := (alloc.vec.Vec.new link.Asked) }

/-- [rime::link::{rime::link::Desk}::hold]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.hold
  (self : link.Desk) (m : Std.Usize) (value : alloc.vec.Vec Std.U8) :
  Result link.Desk
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Asked)
      self.asked m
  let a1 ← link.Asked.held a.step value
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice link.Asked)
      self.asked m
  let v := index_mut_back a1
  ok { self with asked := v }

/-- [rime::link::{rime::link::Desk}::requests]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.requests_loop.body
  (v : alloc.vec.Vec link.Asked) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Asked) v
        m
    if a.due
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Asked)
          v m
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 a1.bytes
      let out1 ← alloc.vec.Vec.push out v1
      ok (cont (iter1, out1))
    else
      let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, out1))

/-- [rime::link::{rime::link::Desk}::requests]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.requests_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Asked)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => link.Desk.requests_loop.body v iter1 out1)
    (iter, out)

/-- [rime::link::{rime::link::Desk}::requests]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.requests
  (self : link.Desk) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  let i := alloc.vec.Vec.len self.asked
  link.Desk.requests_loop { start := 0#usize, «end» := i } self.asked
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::link::{rime::link::Desk}::answers]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.answers
  (self : link.Desk) (g : group.Group) (j : Std.U16) (reply : Slice Std.U8) :
  Result Bool
  := do
  let s ← link.Desk.signers self
  let m ← sets.place s j
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.gid g.gid
  if b
  then
    let b1 ← sets.has s j
    if b1
    then
      let i := alloc.vec.Vec.len self.asked
      if m < i
      then
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            link.Asked) self.asked m
        link.Asked.answers a reply
      else ok false
    else ok false
  else ok false

/-- [rime::link::{rime::link::Desk}::take]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.take_loop.body
  (v : alloc.vec.Vec link.Asked) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Asked) v
        m
    let v1 ← Slice.index_usize replies m
    let s := alloc.vec.Vec.deref v1
    let b ← link.Asked.fits a s
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Asked) v
        m
    let v2 ← Slice.index_usize replies m
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← link.Asked.value a1 s1
    let out1 ← alloc.vec.Vec.push out v3
    ok (cont (iter1, out1, fine && b))

/-- [rime::link::{rime::link::Desk}::take]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Asked)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => link.Desk.take_loop.body v replies iter1 out1
      fine1)
    (iter, out, fine)

/-- [rime::link::{rime::link::Desk}::take]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.take
  (self : link.Desk) (g : group.Group) (replies : Slice (alloc.vec.Vec Std.U8))
  :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i := Slice.len replies
    let i1 := alloc.vec.Vec.len self.asked
    if i != i1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i2 := Slice.len replies
      let (out, fine) ←
        link.Desk.take_loop { start := 0#usize, «end» := i2 } self.asked
          replies (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
      if fine
      then ok (core.result.Result.Ok out)
      else ok (core.result.Result.Err Abort.Refused)

/-- [rime::link::{rime::link::Desk}::early]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.early
  (self : link.Desk) (g : group.Group) (own : Std.U16) (reply : Slice Std.U8) :
  Result (core.result.Result link.Early Abort)
  := do
  let i := alloc.vec.Vec.len self.asked
  if i != 2#usize
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i1 ← link.Desk.signers self
    let b ← sets.has i1 own
    if b
    then
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid
          g.gid
      if b1
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i2 ← link.Desk.signers self
        let «at» ← sets.place i2 own
        let mine ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            link.Asked) self.asked «at»
        let i3 ← 1#usize - «at»
        let theirs ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            link.Asked) self.asked i3
        if mine.due
        then
          if theirs.due
          then
            let b2 ←
              host.Step.Insts.CoreCmpPartialEqStep.eq mine.step
                host.Step.Reveal
            if b2
            then
              let b3 ←
                host.Step.Insts.CoreCmpPartialEqStep.eq theirs.step
                  host.Step.Reveal
              if b3
              then
                let b4 ← link.Asked.fits mine reply
                if b4
                then
                  let v ← link.Asked.value mine reply
                  let v1 ←
                    alloc.vec.CloneVec.clone core.clone.CloneU8 theirs.bytes
                  ok (core.result.Result.Ok
                    { «at», value := v, request := v1 })
                else ok (core.result.Result.Err Abort.Refused)
              else ok (core.result.Result.Err Abort.Refused)
            else ok (core.result.Result.Err Abort.Refused)
          else ok (core.result.Result.Err Abort.Refused)
        else ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Err Abort.Refused)

/-- [rime::link::{rime::link::Desk}::member]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.member (self : link.Desk) (m : Std.Usize) : Result Std.U16 := do
  let i ← link.Desk.signers self
  let v ← sets.members i
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m

/-- [rime::link::{rime::link::Desk}::pair]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.pair
  (self : link.Desk) (e : link.Early) (request : Slice Std.U8) :
  Result link.Desk
  := do
  let i ← 1#usize - e.at
  let i1 ← link.Desk.member self i
  let a ← link.Asked.new self.gid i1 host.Step.Pair request
  let i2 ← 1#usize - e.at
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice link.Asked)
      self.asked i2
  let v := index_mut_back a
  link.Desk.hold { self with asked := v } e.at e.value

/-- [rime::link::{rime::link::Desk}::paired]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.paired_loop.body
  (v : alloc.vec.Vec link.Asked) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Asked) v
        m
    let b ← host.Step.Insts.CoreCmpPartialEqStep.eq a.step host.Step.Pair
    if b
    then ok (cont (iter1, m))
    else ok (cont (iter1, «at»))

/-- [rime::link::{rime::link::Desk}::paired]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.paired_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Asked)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => link.Desk.paired_loop.body v iter1 at1)
    (iter, «at»)

/-- [rime::link::{rime::link::Desk}::paired]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.paired (self : link.Desk) : Result Std.Usize := do
  let «at» := alloc.vec.Vec.len self.asked
  let i := alloc.vec.Vec.len self.asked
  link.Desk.paired_loop { start := 0#usize, «end» := i } self.asked «at»

/-- [rime::link::{rime::link::Desk}::keep]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.keep_loop.body
  (mode : Std.U8) (values : Slice (alloc.vec.Vec Std.U8))
  (members : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (self : link.Desk) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × link.Desk) link.Desk)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some m =>
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        members m
    let b ← sets.has self.gone i
    let v1 ← link.whole s (¬ b)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        members m
    let i2 ← link.slot i1 mode
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self.handles i2
    let v2 := index_mut_back v1
    ok (cont (iter1, { self with handles := v2 }))

/-- [rime::link::{rime::link::Desk}::keep]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.Desk) (mode : Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) (members : alloc.vec.Vec Std.U16) :
  Result link.Desk
  := do
  loop
    (fun (iter1, self1) => link.Desk.keep_loop.body mode values members iter1
      self1)
    (iter, self)

/-- [rime::link::{rime::link::Desk}::keep]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.keep
  (self : link.Desk) (mode : Std.U8) (values : Slice (alloc.vec.Vec Std.U8)) :
  Result link.Desk
  := do
  let i ← link.Desk.signers self
  let members ← sets.members i
  let i1 := alloc.vec.Vec.len members
  link.Desk.keep_loop { start := 0#usize, «end» := i1 } self mode values
    members

/-- [rime::link::{rime::link::Desk}::silent]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.silent_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (members : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (s : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some m =>
    let v ← Slice.index_usize values m
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          members m
      let i1 ← link.alone i
      let s1 ← lift (s ||| i1)
      ok (cont (iter1, s1))
    else ok (cont (iter1, s))

/-- [rime::link::{rime::link::Desk}::silent]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.silent_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (members : alloc.vec.Vec Std.U16)
  (s : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, s1) => link.Desk.silent_loop.body values members iter1 s1)
    (iter, s)

/-- [rime::link::{rime::link::Desk}::silent]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.silent
  (self : link.Desk) (values : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i ← link.Desk.signers self
  let members ← sets.members i
  let i1 := alloc.vec.Vec.len members
  link.Desk.silent_loop { start := 0#usize, «end» := i1 } values members 0#u16

/-- [rime::link::{rime::link::Desk}::forget]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.forget_loop.body
  (parties : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let i ← a / 2#usize
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let b ← sets.has parties i2
    if b
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v a
      let v1 := index_mut_back (alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [rime::link::{rime::link::Desk}::forget]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.forget_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (parties : Std.U16) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v1) => link.Desk.forget_loop.body parties iter1 v1)
    (iter, v)

/-- [rime::link::{rime::link::Desk}::forget]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.forget
  (self : link.Desk) (parties : Std.U16) : Result link.Desk := do
  let i ← lift (self.gone ||| parties)
  let i1 := alloc.vec.Vec.len self.handles
  let v ←
    link.Desk.forget_loop { start := 0#usize, «end» := i1 } self.handles
      parties
  ok { self with handles := v, gone := i }

/-- [rime::link::{rime::link::Desk}::mute]: loop body 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop_body]
def _root_.rime.link.Desk.mute_loop.body
  (parties : Std.U16) (members : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Asked) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    link.Asked)) (alloc.vec.Vec link.Asked))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        members m
    let b ← sets.has parties i
    if b
    then
      let a ← link.Asked.held host.Step.Offer (alloc.vec.Vec.new Std.U8)
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          link.Asked) v m
      let v1 := index_mut_back a
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [rime::link::{rime::link::Desk}::mute]: loop 0:
    Source: 'rime/src/link.rs' -/
@[rust_loop]
def _root_.rime.link.Desk.mute_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Asked)
  (parties : Std.U16) (members : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec link.Asked)
  := do
  loop
    (fun (iter1, v1) => link.Desk.mute_loop.body parties members iter1 v1)
    (iter, v)

/-- [rime::link::{rime::link::Desk}::mute]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.mute
  (self : link.Desk) (parties : Std.U16) : Result link.Desk := do
  let i ← link.Desk.signers self
  let members ← sets.members i
  let i1 := alloc.vec.Vec.len self.asked
  let v ←
    link.Desk.mute_loop { start := 0#usize, «end» := i1 } self.asked parties
      members
  ok { self with asked := v }

/-- [rime::link::{rime::link::Desk}::end]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.end
  (self : link.Desk) (convicted : Std.U16) (suspects : Std.U16) :
  Result link.Desk
  := do
  let named ← lift (convicted ||| suspects)
  let s := alloc.vec.Vec.deref self.order
  let order ← link.put_part s named false (alloc.vec.Vec.new Std.U16)
  let s1 := alloc.vec.Vec.deref self.order
  let order1 ← link.put_part s1 named true order
  let self1 ← link.Desk.forget self named
  ok
    {
      self1
        with
        order := order1, asked := (alloc.vec.Vec.new link.Asked), suspects
    }

/-- [rime::link::{rime::link::Desk}::fail]:
    Source: 'rime/src/link.rs' -/
def _root_.rime.link.Desk.fail
  (self : link.Desk) (e : Abort) (suspects : Std.U16) :
  Result (Bool × link.Desk)
  := do
  match e with
  | Abort.Malformed => ok (false, self)
  | Abort.Coordinator => ok (false, self)
  | Abort.Party j =>
    let i ← link.alone j
    let self1 ← link.Desk.end self i 0#u16
    ok (true, self1)
  | Abort.Nobody =>
    let self1 ← link.Desk.end self 0#u16 suspects
    ok (true, self1)
  | Abort.Refused => ok (false, self)
  | Abort.KeyCheck => ok (false, self)

/-- [rime::open_link::{rime::open_link::OpenRequest}::signers]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenRequest.signers
  (self : open_link.OpenRequest) : Result Std.U16 := do
  open.OpenRequest.impl.signers self.q

/-- [rime::open_link::{rime::open_link::OpenRequest}::ctx]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenRequest.ctx
  (self : open_link.OpenRequest) : Result (Slice Std.U8) := do
  open.OpenRequest.context self.q

/-- [rime::open_link::{rime::open_link::OpenRequest}::msg]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenRequest.msg
  (self : open_link.OpenRequest) : Result (Slice Std.U8) := do
  open.OpenRequest.message self.q

/-- [rime::open_link::{rime::open_link::OpenPair}::request]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenPair.request
  (self : open_link.OpenPair) : Result open_link.OpenRequest := do
  ok self.r

/-- [rime::open_link::{rime::open_link::OpenSigner}::recover]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result open_link.OpenSigner Abort)
  := do
  let r ← session.Signer.recover seed description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f ← params.Row.form val.g.row
    let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
    if b
    then ok (core.result.Result.Ok { x := val })
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      open_link.OpenSigner (core.convert.FromSame Abort) residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::group]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.group
  (self : open_link.OpenSigner) : Result group.Group := do
  session.Signer.group self.x

/-- [rime::open_link::{rime::open_link::OpenSigner}::party]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.party
  (self : open_link.OpenSigner) : Result Std.U16 := do
  session.Signer.party self.x

/-- [rime::open_link::{rime::open_link::OpenSigner}::acknowledge]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.acknowledge
  (self : open_link.OpenSigner) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  confirm.Signer.acknowledge self.x fresh

/-- [rime::open_link::{rime::open_link::OpenSigner}::head]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.head
  (self : open_link.OpenSigner) (step : host.Step) (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  host.head self.x.g.gid self.x.share.i step request

/-- [rime::open_link::{rime::open_link::OpenSigner}::offer]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.offer
  (self : open_link.OpenSigner) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (open.OpenOffer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len request
  if i != 32#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← open.Signer.open_offer self.x fresh
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (o, hd) := val
      let a ← open_link.OpenSigner.head self host.Step.Offer request
      let v ← link.framed a hd
      ok (core.result.Result.Ok (o, v))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (open.OpenOffer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::commit]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.commit
  (self : open_link.OpenSigner) (o : open.OpenOffer) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (open.OpenCommitted × open.OpenOffer ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← open.Signer.open_commit self.x o request fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (c, next, value) := val
    let a ← open_link.OpenSigner.head self host.Step.Commit request
    let v ← link.framed a value
    ok (core.result.Result.Ok (c, next, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (open.OpenCommitted × open.OpenOffer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::read_reveal]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.read_reveal
  (self : open_link.OpenSigner) (c : open.OpenCommitted)
  (request : Slice Std.U8) :
  Result (core.result.Result open_link.OpenRequest Abort)
  := do
  let r ← open.Signer.read_open_reveal self.x c request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← open_link.OpenSigner.head self host.Step.Reveal request
    ok (core.result.Result.Ok { q := val, head := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      open_link.OpenRequest (core.convert.FromSame Abort) residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::reveal]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.reveal
  (self : open_link.OpenSigner) (r : open_link.OpenRequest)
  (gid : Array Std.U8 64#usize) (signers : Std.U16) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result (core.result.Result (open.OpenRevealed × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r1 ← open.Signer.open_reveal self.x r.q gid signers ctx msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (next, value) := val
    let v ← link.framed r.head value
    ok (core.result.Result.Ok (next, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (open.OpenRevealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::sign]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.sign
  (self : open_link.OpenSigner) (r : open.OpenRevealed)
  (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r1 ← open.Signer.open_sign self.x r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← open_link.OpenSigner.head self host.Step.Sign request
    let v ← link.framed a val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::read_pair]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.read_pair
  (self : open_link.OpenSigner) (c : open.OpenCommitted)
  (request : Slice Std.U8) :
  Result (core.result.Result open_link.OpenPair Abort)
  := do
  let r ← open.Signer.read_open_pair self.x c request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (q, other) := val
    let a ← open_link.OpenSigner.head self host.Step.Pair request
    ok (core.result.Result.Ok { r := { q, head := a }, other })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      open_link.OpenPair (core.convert.FromSame Abort) residual

/-- [rime::open_link::{rime::open_link::OpenSigner}::reveal_and_sign]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenSigner.reveal_and_sign
  (self : open_link.OpenSigner) (p : open_link.OpenPair)
  (gid : Array Std.U8 64#usize) (signers : Std.U16) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s := alloc.vec.Vec.deref p.other
  let r ← open.Signer.open_reveal_and_sign self.x p.r.q gid signers ctx msg s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← link.framed p.r.head val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::open_link::suspects_of]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.suspects_of
  (batch1 : Option judge.OpenSession) : Result Std.U16 := do
  match batch1 with
  | none => ok 0#u16
  | some x => judge.OpenSession.suspects x

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::new]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.new
  (g : group.Group) (order : Slice Std.U16) :
  Result (core.result.Result open_link.OpenCoordinator Abort)
  := do
  let f ← params.Row.form g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Open
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r ← link.Desk.new g order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok
        { d := val, batch := none, counts := (0#u64, 0#u64) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        open_link.OpenCoordinator (core.convert.FromSame Abort) residual

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::order]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.order
  (self : open_link.OpenCoordinator) : Result (Slice Std.U16) := do
  link.Desk.impl.order self.d

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::signers]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.signers
  (self : open_link.OpenCoordinator) : Result Std.U16 := do
  link.Desk.signers self.d

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::is_open]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.is_open
  (self : open_link.OpenCoordinator) : Result Bool := do
  ok (core.option.Option.is_some self.batch)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::suspects]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.suspects
  (self : open_link.OpenCoordinator) : Result Std.U16 := do
  ok self.d.suspects

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::attempts]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.attempts
  (self : open_link.OpenCoordinator) : Result (Std.U64 × Std.U64) := do
  ok self.counts

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::answers]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.answers
  (self : open_link.OpenCoordinator) (g : group.Group) (j : Std.U16)
  (reply : Slice Std.U8) :
  Result Bool
  := do
  link.Desk.answers self.d g j reply

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::forget]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.forget
  (self : open_link.OpenCoordinator) (parties : Std.U16) :
  Result open_link.OpenCoordinator
  := do
  let d ← link.Desk.forget self.d parties
  let b := core.option.Option.is_none self.batch
  if b
  then let d1 ← link.Desk.mute d parties
       ok { self with d := d1 }
  else ok { self with d }

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::close]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.close
  (self : open_link.OpenCoordinator) : Result open_link.OpenCoordinator := do
  match self.batch with
  | none => ok self
  | some x =>
    let p ← judge.OpenSession.attempts x
    ok { self with batch := none, counts := p }

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::failed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.failed
  (self : open_link.OpenCoordinator) (e : Abort) :
  Result (Abort × open_link.OpenCoordinator)
  := do
  let i ← open_link.suspects_of self.batch
  let (b, d) ← link.Desk.fail self.d e i
  if b
  then
    let self1 ← open_link.OpenCoordinator.close { self with d }
    ok (e, self1)
  else ok (e, { self with d })

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::offer]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.offer
  (self : open_link.OpenCoordinator) (g : group.Group)
  (names : Slice (Array Std.U8 32#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    open_link.OpenCoordinator)
  := do
  let b := core.option.Option.is_some self.batch
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let (r, d) ← link.Desk.offer self.d g 0#u8 names s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← link.Desk.requests d
      ok (core.result.Result.Ok v, { self with d })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, { self with d })

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::begin]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.begin
  (self : open_link.OpenCoordinator) (g : group.Group)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    open_link.OpenCoordinator)
  := do
  let b := core.option.Option.is_some self.batch
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let r ← link.Desk.take self.d g replies
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← link.Desk.signers self.d
      let s := alloc.vec.Vec.deref val
      let r1 ← judge.OpenSession.begin g i s salts
      match r1 with
      | core.result.Result.Ok p =>
        let (x, requests) := p
        let i1 := alloc.vec.Vec.len val
        let v ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) i1
        let s1 := alloc.vec.Vec.deref v
        let d ← link.Desk.keep self.d 0#u8 s1
        let s2 := alloc.vec.Vec.deref requests
        let d1 ← link.Desk.ask d host.Step.Commit s2
        ok (core.result.Result.Ok requests,
          { self with d := d1, batch := (some x) })
      | core.result.Result.Err a =>
        match a with
        | Abort.Malformed =>
          let s1 := alloc.vec.Vec.deref val
          let d ← link.Desk.keep self.d 0#u8 s1
          let s2 := alloc.vec.Vec.deref val
          let i1 ← link.Desk.silent d s2
          let (_, d1) ← link.Desk.fail d Abort.Malformed i1
          ok (core.result.Result.Err Abort.Malformed, { self with d := d1 })
        | Abort.Coordinator =>
          let s1 := alloc.vec.Vec.deref val
          let d ← link.Desk.keep self.d 0#u8 s1
          let s2 := alloc.vec.Vec.deref val
          let i1 ← link.Desk.silent d s2
          let (_, d1) ← link.Desk.fail d Abort.Coordinator i1
          ok (core.result.Result.Err Abort.Coordinator, { self with d := d1 })
        | Abort.Party _ =>
          let s1 := alloc.vec.Vec.deref val
          let d ← link.Desk.keep self.d 0#u8 s1
          let s2 := alloc.vec.Vec.deref val
          let i1 ← link.Desk.silent d s2
          let (_, d1) ← link.Desk.fail d a i1
          ok (core.result.Result.Err a, { self with d := d1 })
        | Abort.Nobody =>
          let s1 := alloc.vec.Vec.deref val
          let d ← link.Desk.keep self.d 0#u8 s1
          let s2 := alloc.vec.Vec.deref val
          let i1 ← link.Desk.silent d s2
          let (_, d1) ← link.Desk.fail d Abort.Nobody i1
          ok (core.result.Result.Err Abort.Nobody, { self with d := d1 })
        | Abort.Refused => ok (core.result.Result.Err Abort.Refused, self)
        | Abort.KeyCheck =>
          let s1 := alloc.vec.Vec.deref val
          let d ← link.Desk.keep self.d 0#u8 s1
          let s2 := alloc.vec.Vec.deref val
          let i1 ← link.Desk.silent d s2
          let (_, d1) ← link.Desk.fail d Abort.KeyCheck i1
          ok (core.result.Result.Err Abort.KeyCheck, { self with d := d1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

/-- [rime::open_link::committed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.committed
  (batch1 : Option judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    (Option judge.OpenSession))
  := do
  match batch1 with
  | none => ok (core.result.Result.Err Abort.Refused, none)
  | some x =>
    let (r, x1) ← judge.OpenSession.committed x g values
    ok (r, some x1)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::committed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.committed
  (self : open_link.OpenCoordinator) (g : group.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × open_link.OpenCoordinator)
  := do
  let r ← link.Desk.take self.d g replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (r1, o) ← open_link.committed self.batch g s
    match r1 with
    | core.result.Result.Ok next =>
      let s1 := alloc.vec.Vec.deref next
      let d ← link.Desk.keep self.d 0#u8 s1
      let d1 ← link.Desk.rest d
      ok (core.result.Result.Ok (), { self with d := d1, batch := o })
    | core.result.Result.Err e =>
      let (a, self1) ←
        open_link.OpenCoordinator.failed { self with batch := o } e
      ok (core.result.Result.Err a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime::open_link::reveal]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.reveal
  (batch1 : Option judge.OpenSession) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (aud : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    (Option judge.OpenSession))
  := do
  match batch1 with
  | none => ok (core.result.Result.Err Abort.Refused, none)
  | some x =>
    let (r, x1) ← judge.OpenSession.reveal x g ctx msg aud
    ok (r, some x1)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::reveal]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.reveal
  (self : open_link.OpenCoordinator) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (aud : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    open_link.OpenCoordinator)
  := do
  let (r, o) ← open_link.reveal self.batch g ctx msg aud
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let d ← link.Desk.ask self.d host.Step.Reveal s
    ok (core.result.Result.Ok val, { self with d, batch := o })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, { self with batch := o })

/-- [rime::open_link::request_pair]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.request_pair
  (batch1 : Option judge.OpenSession) (g : group.Group) (own : Std.U16)
  (q : Slice Std.U8) (value : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (Option
    judge.OpenSession))
  := do
  match batch1 with
  | none => ok (core.result.Result.Err Abort.Refused, none)
  | some x =>
    let (r, x1) ← host.OpenSession.request_pair x g own q value
    ok (r, some x1)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::request_pair]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.request_pair
  (self : open_link.OpenCoordinator) (g : group.Group) (own : Std.U16)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    open_link.OpenCoordinator)
  := do
  let r ← link.Desk.early self.d g own reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.request
    let s1 := alloc.vec.Vec.deref val.value
    let (r1, o) ← open_link.request_pair self.batch g own s s1
    match r1 with
    | core.result.Result.Ok request =>
      let s2 := alloc.vec.Vec.deref request
      let d ← link.Desk.pair self.d val s2
      ok (r1, { self with d, batch := o })
    | core.result.Result.Err e =>
      let (a, self1) ←
        open_link.OpenCoordinator.failed { self with batch := o } e
      ok (core.result.Result.Err a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::split]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.split
  (self : open_link.OpenCoordinator) («at» : Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len values
  if «at» >= i
  then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), values)
  else
    let i1 ← link.Desk.member self.d «at»
    let v ← Slice.index_usize values «at»
    let s := alloc.vec.Vec.deref v
    let r ← judge.OpenSession.split_reply i1 s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (value, rest) := val
      let (v1, index_mut_back) ← Slice.index_mut_usize values «at»
      let values1 := index_mut_back v1
      let values2 ← Slice.update values1 «at» value
      ok (core.result.Result.Ok rest, values2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, values)

/-- [rime::open_link::revealed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.revealed
  (batch1 : Option judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    (Option judge.OpenSession))
  := do
  match batch1 with
  | none => ok (core.result.Result.Err Abort.Refused, none)
  | some x =>
    let (r, x1) ← judge.OpenSession.revealed x g values
    ok (r, some x1)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::revealed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.revealed
  (self : open_link.OpenCoordinator) (g : group.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    open_link.OpenCoordinator)
  := do
  let r ← link.Desk.take self.d g replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «at» ← link.Desk.paired self.d
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
    let (r1, s1) ← open_link.OpenCoordinator.split self «at» s
    match r1 with
    | core.result.Result.Ok rest =>
      let val1 := deref_mut_back s1
      let s2 := alloc.vec.Vec.deref val1
      let (r2, o) ← open_link.revealed self.batch g s2
      match r2 with
      | core.result.Result.Ok requests =>
        let s3 := alloc.vec.Vec.deref requests
        let d ← link.Desk.ask self.d host.Step.Sign s3
        let i := alloc.vec.Vec.len val1
        let d1 ← if «at» < i
                 then link.Desk.hold d «at» rest
                 else ok d
        let v ← link.Desk.requests d1
        ok (core.result.Result.Ok v, { self with d := d1, batch := o })
      | core.result.Result.Err e =>
        let (a, self1) ←
          open_link.OpenCoordinator.failed { self with batch := o } e
        ok (core.result.Result.Err a, self1)
    | core.result.Result.Err e =>
      let (a, self1) ← open_link.OpenCoordinator.failed self e
      ok (core.result.Result.Err a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self)

/-- [rime::open_link::signed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.signed
  (batch1 : Option judge.OpenSession) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) × (Option
    judge.OpenSession))
  := do
  match batch1 with
  | none => ok (core.result.Result.Err Abort.Refused, none)
  | some x => let (r, x1) ← judge.OpenSession.signed x g values
              ok (r, some x1)

/-- [rime::open_link::{rime::open_link::OpenCoordinator}::signed]:
    Source: 'rime/src/open_link.rs' -/
def _root_.rime.open_link.OpenCoordinator.signed
  (self : open_link.OpenCoordinator) (g : group.Group)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    open_link.OpenCoordinator)
  := do
  let r ← link.Desk.take self.d g replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (r1, o) ← open_link.signed self.batch g s
    match r1 with
    | core.result.Result.Ok sig =>
      let b := core.option.Option.is_some sig
      if b
      then
        let d ← link.Desk.end self.d 0#u16 0#u16
        let self1 ← open_link.OpenCoordinator.close { self with d, batch := o }
        ok (r1, self1)
      else
        let i ← open_link.suspects_of o
        let d ← link.Desk.end self.d 0#u16 i
        let self1 ← open_link.OpenCoordinator.close { self with d, batch := o }
        ok (r1, self1)
    | core.result.Result.Err e =>
      let (a, self1) ←
        open_link.OpenCoordinator.failed { self with batch := o } e
      ok (core.result.Result.Err a, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

end rime
