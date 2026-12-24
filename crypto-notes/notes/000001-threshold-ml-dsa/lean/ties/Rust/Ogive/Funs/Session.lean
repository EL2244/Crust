-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Chain
import Rust.Ogive.Funs.Coordinator
import Rust.Ogive.Funs.Ext
import Rust.Ogive.Funs.Group
import Rust.Ogive.Funs.Halves
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.List
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Response
import Rust.Ogive.Funs.RimeSrcParts
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Stage
import Rust.Ogive.Funs.Wipe
import Rust.Std.Extra.Keep
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::session::{impl core::clone::Clone for ogive::session::Plan}::clone]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Plan.Insts.CoreCloneClone.clone
  (self : session.Plan) : Result session.Plan := do
  ok self

/-- Trait implementation: [ogive::session::{impl core::clone::Clone for ogive::session::Plan}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.Plan.Insts.CoreCloneClone : core.clone.Clone session.Plan := {
  clone := session.Plan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::session::{impl core::marker::Copy for ogive::session::Plan}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.Plan.Insts.CoreMarkerCopy : core.marker.Copy session.Plan := {
  cloneInst := session.Plan.Insts.CoreCloneClone
}

/-- Trait implementation: [ogive::session::{impl core::marker::StructuralPartialEq for ogive::session::Awaits}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.Awaits.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq session.Awaits := {
}

/-- [ogive::session::{impl core::cmp::PartialEq<ogive::session::Awaits> for ogive::session::Awaits}::eq]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Awaits.Insts.CoreCmpPartialEqAwaits.eq
  (self : session.Awaits) (other : session.Awaits) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [ogive::session::{impl core::cmp::PartialEq<ogive::session::Awaits> for ogive::session::Awaits}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
impl_def session.Awaits.Insts.CoreCmpPartialEqAwaits : core.cmp.PartialEq
  session.Awaits session.Awaits := {
  eq := session.Awaits.Insts.CoreCmpPartialEqAwaits.eq
  ne := core.cmp.PartialEq.ne.trait_default
    session.Awaits.Insts.CoreCmpPartialEqAwaits
}

/-- [ogive::session::{impl core::cmp::Eq for ogive::session::Awaits}::assert_fields_are_eq]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Awaits.Insts.CoreCmpEq.assert_fields_are_eq
  (self : session.Awaits) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::session::{impl core::cmp::Eq for ogive::session::Awaits}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.Awaits.Insts.CoreCmpEq : core.cmp.Eq session.Awaits := {
  partialEqInst := session.Awaits.Insts.CoreCmpPartialEqAwaits
  assert_fields_are_eq := session.Awaits.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [ogive::session::{impl core::marker::StructuralPartialEq for ogive::session::End}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.End.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq session.End := {
}

/-- [ogive::session::{impl core::cmp::PartialEq<ogive::session::End> for ogive::session::End}::eq]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.End.Insts.CoreCmpPartialEqEnd.eq
  (self : session.End) (other : session.End) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [ogive::session::{impl core::cmp::PartialEq<ogive::session::End> for ogive::session::End}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
impl_def session.End.Insts.CoreCmpPartialEqEnd : core.cmp.PartialEq session.End
  session.End := {
  eq := session.End.Insts.CoreCmpPartialEqEnd.eq
  ne := core.cmp.PartialEq.ne.trait_default
    session.End.Insts.CoreCmpPartialEqEnd
}

/-- [ogive::session::{impl core::cmp::Eq for ogive::session::End}::assert_fields_are_eq]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.End.Insts.CoreCmpEq.assert_fields_are_eq
  (self : session.End) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::session::{impl core::cmp::Eq for ogive::session::End}]
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.End.Insts.CoreCmpEq : core.cmp.Eq session.End := {
  partialEqInst := session.End.Insts.CoreCmpPartialEqEnd
  assert_fields_are_eq := session.End.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [ogive::session::number]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.number_loop.body
  (pools : alloc.vec.Vec (Array Std.U8 16#usize))
  (pool1 : Array Std.U8 16#usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len pools
  if «at» < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) pools «at»
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a pool1
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [ogive::session::number]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.number_loop
  (pools : alloc.vec.Vec (Array Std.U8 16#usize))
  (pool1 : Array Std.U8 16#usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => session.number_loop.body pools pool1 at1)
    «at»

/-- [ogive::session::number]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.number
  (pools : alloc.vec.Vec (Array Std.U8 16#usize))
  (pool1 : Array Std.U8 16#usize) :
  Result (Std.U8 × (alloc.vec.Vec (Array Std.U8 16#usize)))
  := do
  let «at» ← session.number_loop pools pool1 0#usize
  let i := alloc.vec.Vec.len pools
  let pools1 ← if «at» = i
               then alloc.vec.Vec.push pools pool1
               else ok pools
  let i1 ← lift (UScalar.cast .U8 «at»)
  ok (i1, pools1)

/-- [ogive::session::slots_fit]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.slots_fit (form : params.Form) (w : Std.Usize) : Result Bool := do
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Slots
  if b
  then if w >= 1#usize
       then ok (w <= params.SLOTS)
       else ok false
  else ok (w = 0#usize)

/-- [ogive::session::{ogive::coordinator::Coordinator}::most]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Coordinator.most
  (self : coordinator.Coordinator) (pool1 : Array Std.U8 16#usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let f ← group.Group.form self.g
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Three
  if b
  then
    let r ← coordinator.Coordinator.left self pool1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, i) := val
      let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i params.PLACES
      ok (core.result.Result.Ok i1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Ok params.PLACES)

/-- [ogive::session::{ogive::coordinator::Coordinator}::admits]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Coordinator.admits
  (self : coordinator.Coordinator) (approvers : Std.U16) (plan : session.Plan)
  (taken : Slice Std.U8) :
  Result Bool
  := do
  let form ← group.Group.form self.g
  let i ← lift (~~~ self.set)
  let i1 ← lift (approvers &&& i)
  let listed : Bool ←
    if i1 = 0#u16
    then
      do
      let i2 ← sets.size approvers
      let i3 ← group.Group.approvers self.g
      ok (i2 = i3)
    else ok false
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Three
  let linked : Bool ←
    if b
    then ok true
    else do
         let b1 ← core.slice.Slice.is_empty taken
         ok (¬ b1)
  if linked
  then
    if listed
    then
      let b1 ← session.slots_fit form plan.slots
      if b1
      then
        if plan.first != 0#usize
        then ok (plan.later != 0#usize)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [ogive::session::{ogive::coordinator::Coordinator}::flags]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Coordinator.flags_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (flags : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some «at» =>
    let v ← Slice.index_usize replies «at»
    let i ← core.num.Usize.div_ceil s 8#usize
    let i1 ← flags + i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := flags, «end» := i1 }
    let b ← pack.holds_bits s1 s
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err Abort.Malformed))

/-- [ogive::session::{ogive::coordinator::Coordinator}::flags]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Coordinator.flags_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (flags : Std.Usize) (s : Std.Usize)
  :
  Result (core.result.Result Unit Abort)
  := do
  loop
    (fun iter1 => session.Coordinator.flags_loop.body replies flags s iter1)
    iter

/-- [ogive::session::{ogive::coordinator::Coordinator}::flags]:
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.Coordinator.flags
  (replies : Slice (alloc.vec.Vec Std.U8)) (flags : Std.Usize) (s : Std.Usize)
  :
  Result (core.result.Result Unit Abort)
  := do
  session.Coordinator.flags_loop { start := 0#usize, «end» := 4#usize } replies
    flags s

/-- [ogive::session::{ogive::coordinator::Coordinator}::list]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Coordinator.list_loop0.body
  (attempts : alloc.vec.Vec coordinator.Opened)
  (iter : core.ops.range.Range Std.Usize)
  (pools : alloc.vec.Vec (Array Std.U8 16#usize))
  (named : alloc.vec.Vec Std.U8)
  (contents : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 16#usize)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.U8
    64#usize))) ((alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pools, named, contents))
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Opened) attempts k
    let (i, pools1) ← session.number pools o1.pool
    let named1 ← alloc.vec.Vec.push named i
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Opened) attempts k
    let a ← lift (core.num.U16.to_le_bytes o2.j)
    let s ← lift (Array.to_slice a)
    let named2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 named1 s
    let o3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Opened) attempts k
    let contents1 ← alloc.vec.Vec.push contents o3.ct
    ok (cont (iter1, pools1, named2, contents1))

/-- [ogive::session::{ogive::coordinator::Coordinator}::list]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Coordinator.list_loop0
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec coordinator.Opened)
  (pools : alloc.vec.Vec (Array Std.U8 16#usize))
  (named : alloc.vec.Vec Std.U8)
  (contents : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 16#usize)) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, pools1, named1, contents1) =>
      session.Coordinator.list_loop0.body attempts iter1 pools1 named1
      contents1)
    (iter, pools, named, contents)

/-- [ogive::session::{ogive::coordinator::Coordinator}::list]: loop body 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Coordinator.list_loop1.body
  (pools : alloc.vec.Vec (Array Std.U8 16#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        16#usize)) pools m
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [ogive::session::{ogive::coordinator::Coordinator}::list]: loop 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Coordinator.list_loop1
  (iter : core.ops.range.Range Std.Usize)
  (pools : alloc.vec.Vec (Array Std.U8 16#usize)) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Coordinator.list_loop1.body pools iter1 out1)
    (iter, out)

/-- [ogive::session::{ogive::coordinator::Coordinator}::list]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Coordinator.list
  (self : coordinator.Coordinator) (pool1 : Array Std.U8 16#usize)
  (approvers : Std.U16) (plan : session.Plan) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (session.Session × (alloc.vec.Vec Std.U8)) Abort)
    × coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.pool self pool1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let known ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) self.pools val
    let taken ← alloc.vec.CloneVec.clone core.clone.CloneU8 known.taken
    let i := alloc.vec.Vec.len self.free
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize plan.places i
    let r1 ← session.Coordinator.most self pool1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 val1
      if count = 0#usize
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let i2 := Slice.len ctx
        if i2 > 255#usize
        then ok (core.result.Result.Err Abort.Refused, self)
        else
          let s := alloc.vec.Vec.deref taken
          let b ← session.Coordinator.admits self approvers plan s
          if b
          then
            let (later, v) ←
              alloc.vec.Vec.split_off core.core.clone.CloneGlobal self.free
                count
            let (attempts, v1) := core.mem.replace v later
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ pool1 ] : Array
                (Array Std.U8 16#usize) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let i3 ← lift (UScalar.cast .U8 count)
            let y1 ←
              lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array
                Std.U8 1#usize))
            let ret1 := alloc.slice.Slice.into_vec y1
            let (pools, named, contents) ←
              session.Coordinator.list_loop0
                { start := 0#usize, «end» := count } attempts ret ret1
                (alloc.vec.Vec.new (Array Std.U8 64#usize))
            let s1 ← lift (Array.to_slice pool1)
            let a ← lift (core.num.U16.to_le_bytes self.set)
            let s2 ← lift (Array.to_slice a)
            let v2 ← pack.join s1 s2
            let s3 := alloc.vec.Vec.deref v2
            let a1 ← lift (core.num.U16.to_le_bytes approvers)
            let s4 ← lift (Array.to_slice a1)
            let out ← pack.join s3 s4
            let i4 ← lift (UScalar.cast .U8 plan.slots)
            let i5 := alloc.vec.Vec.len pools
            let i6 ← lift (UScalar.cast .U8 i5)
            let i7 ← i6 - 1#u8
            let s5 ← lift (Array.to_slice (Array.make 2#usize [ i4, i7 ]))
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
            let i8 := alloc.vec.Vec.len pools
            let out2 ←
              session.Coordinator.list_loop1 { start := 1#usize, «end» := i8 }
                pools out1
            let s6 := alloc.vec.Vec.deref named
            let out3 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s6
            let i9 := Slice.len ctx
            let i10 ← lift (UScalar.cast .U8 i9)
            let out4 ← alloc.vec.Vec.push out3 i10
            let s7 := alloc.vec.Vec.deref out4
            let v3 ← pack.join s7 ctx
            let s8 := alloc.vec.Vec.deref v3
            let out5 ← pack.join s8 msg
            let o ← rime.parts.message_hash self.g.tr ctx msg
            let r2 ← core.option.Option.ok_or o Abort.Refused
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s9 := alloc.vec.Vec.deref out5
              let r3 ← list.read_list s9
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let s10 := alloc.vec.Vec.deref contents
                let d1 ← list.digest self.g known.seen.pid val3 val2 s10
                let ctx1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 ctx
                let msg1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 msg
                let digests ←
                  alloc.vec.from_elem (core.clone.CloneArray 64#usize
                    core.clone.CloneU8) d1 3#usize
                ok (core.result.Result.Ok
                  ({
                     gid := self.g.gid,
                     pool := pool1,
                     plan,
                     ctx := ctx1,
                     msg := msg1,
                     mu := val2,
                     d1,
                     attempts,
                     awaits := session.Awaits.List,
                     coin := (alloc.vec.Vec.new Std.U8),
                     done := 0#usize,
                     stage := (alloc.vec.Vec.new session.Place),
                     called := 0#usize,
                     digests,
                     taken
                   }, out5), { self with free := v1 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (session.Session × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame Abort) residual
                ok (r4, { self with free := v1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (session.Session × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
              ok (r3, { self with free := v1 })
          else ok (core.result.Result.Err Abort.Refused, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Session × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Session × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
    ok (r1, self)

/-- [ogive::session::{ogive::session::Session}::name]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.name
  (self : session.Session) : Result (Array Std.U8 16#usize) := do
  list.name_of self.d1

/-- [ogive::session::{ogive::session::Session}::toss]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.toss_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (three : Bool)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some «at» =>
    let (own, other) ←
      if three
      then do
           let i ← «at» + 2#usize
           let i1 ← i % 3#usize
           ok («at», i1)
      else
        do
        let i ← «at» / 2#usize
        let i1 ← «at» / 2#usize
        let i2 ← 1#usize - i1
        ok (i, i2)
    let i ← 32#usize * own
    let i1 ← own + 1#usize
    let i2 ← 32#usize * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i, «end» := i2 }
    let v1 ← Slice.index_usize replies «at»
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v1 { «end» := 32#usize }
    let s2 ← wipe.xor s s1
    let v2 := index_mut_back s2
    let i3 ← 32#usize * other
    let i4 ← other + 1#usize
    let i5 ← 32#usize * i4
    let (s3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v2 { start := i3, «end» := i5 }
    let v3 ← Slice.index_usize replies «at»
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v3 { start := 32#usize }
    let s5 ← wipe.xor s3 s4
    let v4 := index_mut_back1 s5
    ok (cont (iter1, v4))

/-- [ogive::session::{ogive::session::Session}::toss]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.toss_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (three : Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => session.Session.toss_loop.body replies three iter1 v1)
    (iter, v)

/-- [ogive::session::{ogive::session::Session}::toss]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.toss
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × session.Session)
  := do
  let r ← coordinator.Coordinator.lengths c replies 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let f ← group.Group.form c.g
    let three ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Three
    let i ← if three
            then ok 96#usize
            else ok 64#usize
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let i1 := Slice.len replies
    let v1 ←
      session.Session.toss_loop { start := 0#usize, «end» := i1 } v replies
        three
    ok (core.result.Result.Ok (), { self with coin := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::session::{ogive::session::Session}::asks]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.asks_loop.body
  (head : Slice Std.U8) (tails : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (three : Bool) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session ×
    Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × session.Session))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some «at» =>
    let v ← Slice.index_usize tails «at»
    let s := alloc.vec.Vec.deref v
    let v1 ← pack.join head s
    let out1 ← alloc.vec.Vec.push out v1
    if three
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.digests «at»
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) out1 «at»
      let s1 := alloc.vec.Vec.deref v2
      let a1 ← stage.asked a s1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.digests «at»
      let v3 := index_mut_back a1
      ok (cont (iter1, { self with digests := v3 }, true, out1))
    else ok (cont (iter1, self, false, out1))

/-- [ogive::session::{ogive::session::Session}::asks]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.asks_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (three : Bool) (head : Slice Std.U8) (tails : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × session.Session)
  := do
  loop
    (fun (iter1, self1, three1, out1) => session.Session.asks_loop.body head
      tails iter1 self1 three1 out1)
    (iter, self, three, out)

/-- [ogive::session::{ogive::session::Session}::asks]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.asks
  (self : session.Session) (three : Bool) (head : Slice Std.U8)
  (tails : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × session.Session)
  := do
  let i := Slice.len tails
  session.Session.asks_loop { start := 0#usize, «end» := i } self three head
    tails (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [ogive::session::{ogive::session::Session}::test]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.test_loop0.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec coordinator.Opened) (v1 : alloc.vec.Vec Std.U8)
  (g : group.Group) (wanted : Std.Usize) («end» : Std.Usize)
  («from» : Std.Usize) (v2 : alloc.vec.Vec session.Place) :
  Result (ControlFlow (Std.Usize × (alloc.vec.Vec session.Place)) (Std.Usize ×
    (alloc.vec.Vec session.Place)))
  := do
  if «from» < «end»
  then
    let i := alloc.vec.Vec.len v2
    if i < wanted
    then
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Opened) v «from»
      let s := alloc.vec.Vec.deref o.w
      let s1 := alloc.vec.Vec.deref v1
      let o1 ← list.pick g a s s1 a1 «from»
      let v3 ←
        match o1 with
        | none => ok v2
        | some p =>
          let (pick, shift) := p
          alloc.vec.Vec.push v2 ({ k := «from», pick, shift } : session.Place)
      let i1 ← «from» + 1#usize
      ok (cont (i1, v3))
    else ok (done («from», v2))
  else ok (done («from», v2))

/-- [ogive::session::{ogive::session::Session}::test]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.test_loop0
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec coordinator.Opened) (v1 : alloc.vec.Vec Std.U8)
  («from» : Std.Usize) (v2 : alloc.vec.Vec session.Place) (g : group.Group)
  (wanted : Std.Usize) («end» : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec session.Place))
  := do
  loop
    (fun (from1, v3) => session.Session.test_loop0.body a a1 v v1 g wanted
      «end» from1 v3)
    («from», v2)

/-- [ogive::session::{ogive::session::Session}::test]: loop body 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.test_loop1.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec coordinator.Opened) (v1 : alloc.vec.Vec Std.U8)
  (g : group.Group) (wanted : Std.Usize) («end» : Std.Usize)
  («from» : Std.Usize) (v2 : alloc.vec.Vec session.Place) :
  Result (ControlFlow (Std.Usize × (alloc.vec.Vec session.Place)) (Std.Usize ×
    (alloc.vec.Vec session.Place)))
  := do
  if «from» < «end»
  then
    let i := alloc.vec.Vec.len v2
    if i < wanted
    then
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Opened) v «from»
      let s := alloc.vec.Vec.deref o.w
      let s1 := alloc.vec.Vec.deref v1
      let o1 ← list.pick g a s s1 a1 «from»
      let v3 ←
        match o1 with
        | none => ok v2
        | some p =>
          let (pick, shift) := p
          alloc.vec.Vec.push v2 ({ k := «from», pick, shift } : session.Place)
      let i1 ← «from» + 1#usize
      ok (cont (i1, v3))
    else ok (done («from», v2))
  else ok (done («from», v2))

/-- [ogive::session::{ogive::session::Session}::test]: loop 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.test_loop1
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec coordinator.Opened) (v1 : alloc.vec.Vec Std.U8)
  («from» : Std.Usize) (v2 : alloc.vec.Vec session.Place) (g : group.Group)
  (wanted : Std.Usize) («end» : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec session.Place))
  := do
  loop
    (fun (from1, v3) => session.Session.test_loop1.body a a1 v v1 g wanted
      «end» from1 v3)
    («from», v2)

/-- [ogive::session::{ogive::session::Session}::test]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.test
  (self : session.Session) (c : coordinator.Coordinator)
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  let f ← group.Group.form c.g
  let three ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Three
  let r ← coordinator.Coordinator.pool c self.pool
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let wanted ←
      if self.plan.slots > 0#usize
      then ok params.PLACES
      else
        if self.done = 0#usize
        then ok self.plan.first
        else ok self.plan.later
    if three
    then
      let i := alloc.vec.Vec.len self.attempts
      let r1 ← coordinator.Coordinator.left c self.pool
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (_, i1) := val1
        let i2 ← self.done + i1
        let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
        let (i3, v) ←
          session.Session.test_loop0 self.mu self.d1 self.attempts self.coin
            self.done (alloc.vec.Vec.new session.Place) c.g wanted «end»
        let b ← alloc.vec.Vec.is_empty Global v
        if b
        then
          let a ← session.Session.name { self with done := i3, stage := v }
          ok (core.result.Result.Ok (session.Next.Spent a), c)
        else
          let a ← session.Session.name { self with done := i3, stage := v }
          let s ← lift (Array.to_slice a)
          let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          let i4 ← i3 - self.done
          let i5 ← lift (UScalar.cast .U8 i4)
          let head1 ← alloc.vec.Vec.push head i5
          let k ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              coordinator.Known) c.pools val
          let a1 ← lift (core.num.U16.to_le_bytes k.counter)
          let s1 ← lift (Array.to_slice a1)
          let head2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head1 s1
          let i6 := alloc.vec.Vec.len v
          let i7 ← lift (UScalar.cast .U16 i6)
          let (k1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              coordinator.Known) c.pools val
          let i8 ← k1.counter + i7
          let s2 := alloc.vec.Vec.deref head2
          let s3 := alloc.vec.Vec.deref tails
          let (out, self1) ←
            session.Session.asks { self with done := i3, stage := v } true s2
              s3
          let v1 := index_mut_back { k1 with counter := i8 }
          ok (core.result.Result.Ok (session.Next.Test
            { self1 with awaits := session.Awaits.Test } out),
            { c with pools := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.Next (core.convert.FromSame Abort) residual
        ok (r2, c)
    else
      let «end» := alloc.vec.Vec.len self.attempts
      let (i, v) ←
        session.Session.test_loop1 self.mu self.d1 self.attempts self.coin
          self.done (alloc.vec.Vec.new session.Place) c.g wanted «end»
      let b ← alloc.vec.Vec.is_empty Global v
      if b
      then
        let a ← session.Session.name { self with done := i, stage := v }
        ok (core.result.Result.Ok (session.Next.Spent a), c)
      else
        let a ← session.Session.name { self with done := i, stage := v }
        let s ← lift (Array.to_slice a)
        let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let i1 ← lift (UScalar.cast .U8 self.done)
        let head1 ← alloc.vec.Vec.push head i1
        let i2 ← i - self.done
        let i3 ← lift (UScalar.cast .U8 i2)
        let head2 ← alloc.vec.Vec.push head1 i3
        let s1 := alloc.vec.Vec.deref head2
        let s2 := alloc.vec.Vec.deref tails
        let (out, self1) ←
          session.Session.asks { self with done := i, stage := v } false s1 s2
        ok (core.result.Result.Ok (session.Next.Test
          { self1 with awaits := session.Awaits.Test } out), c)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Next (core.convert.FromSame Abort) residual
    ok (r1, c)

/-- [ogive::session::{ogive::session::Session}::word]: loop body 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.word_loop0_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (s : Std.Usize) (size : Std.Usize)
  (width : Std.Usize) («at» : Std.Usize) (leader : alloc.vec.Vec Std.U8)
  (holder : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (word : Std.U64) («from» : Std.Usize) (lacked : pack.Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.Usize ×
    pack.Bits) (Std.U64 × pack.Bits))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (word, lacked))
  | some k =>
    let s1 := alloc.vec.Vec.deref leader
    let i ← width * k
    let i1 ← pack.bits_at s1 i width
    let i2 ← lift (UScalar.cast .U64 size)
    let veiled ← i1 + i2
    let s2 := alloc.vec.Vec.deref holder
    let i3 ← s + k
    let i4 ← width * i3
    let i5 ← pack.bits_at s2 i4 width
    let i6 ← veiled - i5
    let i7 ← lift (UScalar.cast .Usize i6)
    let o1 ← i7 % size
    let i8 ← lift (UScalar.cast .U64 o1)
    let lacked1 ← pack.Bits.put lacked i8 width
    let v ← Slice.index_usize replies «at»
    let s3 := alloc.vec.Vec.deref v
    let i9 ← s - k
    let i10 ← i9 * o1
    let i11 ← «from» + i10
    let i12 ← s - k
    let row ← pack.bits_at s3 i11 i12
    let v1 ← Slice.index_usize replies «at»
    let s4 := alloc.vec.Vec.deref v1
    let i13 ← s - k
    let i14 ← i13 * size
    let i15 ← «from» + i14
    let i16 ← s - k
    let i17 ← pack.bits_at s4 i15 i16
    let i18 ← lift (row ^^^ i17)
    let i19 ← i18 <<< k
    let word1 ← lift (word ^^^ i19)
    let i20 ← s - k
    let i21 ← size + 1#usize
    let i22 ← i20 * i21
    let from1 ← «from» + i22
    ok (cont (iter1, word1, from1, lacked1))

/-- [ogive::session::{ogive::session::Session}::word]: loop 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.word_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (s : Std.Usize) (size : Std.Usize)
  (width : Std.Usize) (word : Std.U64) («at» : Std.Usize)
  (leader : alloc.vec.Vec Std.U8) (holder : alloc.vec.Vec Std.U8)
  («from» : Std.Usize) (lacked : pack.Bits) :
  Result (Std.U64 × pack.Bits)
  := do
  loop
    (fun (iter1, word1, from1, lacked1) =>
      session.Session.word_loop0_loop0.body replies s size width «at» leader
      holder iter1 word1 from1 lacked1)
    (iter, word, «from», lacked)

/-- [ogive::session::{ogive::session::Session}::word]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.word_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (s : Std.Usize) (size : Std.Usize)
  (width : Std.Usize) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64)
  (told : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (core.result.Result (Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (word, told)))
  | some «at» =>
    let v ← Slice.index_usize replies «at»
    let s1 := alloc.vec.Vec.deref v
    let b ← pack.holds_bits s1 bits
    if b
    then
      let i ← «at» + 1#usize
      let i1 ← i % 3#usize
      let leader ← Slice.index_usize replies i1
      let i2 ← «at» + 2#usize
      let i3 ← i2 % 3#usize
      let holder ← Slice.index_usize replies i3
      let i4 ← 2#usize * s
      let «from» ← i4 * width
      let i5 ← s * width
      let lacked ← pack.Bits.new i5
      let (word1, lacked1) ←
        session.Session.word_loop0_loop0 { start := 0#usize, «end» := s }
          replies s size width word «at» leader holder «from» lacked
      let v1 := lacked1.bytes
      let s2 := alloc.vec.Vec.deref v1
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let told1 ← alloc.vec.Vec.push told v2
      ok (cont (iter1, word1, told1))
    else ok (done (core.result.Result.Err Abort.Malformed))

/-- [ogive::session::{ogive::session::Session}::word]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.word_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (s : Std.Usize) (size : Std.Usize)
  (width : Std.Usize) (bits : Std.Usize) (word : Std.U64)
  (told : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    Abort)
  := do
  loop
    (fun (iter1, word1, told1) => session.Session.word_loop0.body replies s
      size width bits iter1 word1 told1)
    (iter, word, told)

/-- [ogive::session::{ogive::session::Session}::word]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.word
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    Abort)
  := do
  let row ← group.Group.row c.g
  let s := alloc.vec.Vec.len self.stage
  let size ← params.Row.circle row
  let width ← lift (UScalar.cast .Usize row.bits)
  let bits ← stage.reply_bits row s
  let i ← core.num.Usize.div_ceil bits 8#usize
  let r ← coordinator.Coordinator.lengths c replies i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    session.Session.word_loop0 { start := 0#usize, «end» := 3#usize } replies s
      size width bits 0#u64 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (core.convert.FromSame
      Abort) residual

/-- [ogive::session::{ogive::session::Session}::scored]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.scored
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  let r ← session.Session.word self c replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (word, told) := val
    if word = 0#u64
    then session.Session.test self c told
    else
      let i ← core.num.U64.trailing_zeros word
      let i1 ← lift (UScalar.cast .Usize i)
      let a ← session.Session.name { self with called := i1 }
      let s ← lift (Array.to_slice a)
      let i2 ← lift (UScalar.cast .U8 i1)
      let i3 ← i2 + 1#u8
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
      let v ← pack.join s s1
      let s2 := alloc.vec.Vec.deref v
      let s3 := alloc.vec.Vec.deref told
      let (out, self1) ←
        session.Session.asks { self with called := i1 } true s2 s3
      ok (core.result.Result.Ok (session.Next.Call
        { self1 with awaits := session.Awaits.Call } out), c)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Next (core.convert.FromSame Abort) residual
    ok (r1, c)

/-- [ogive::session::read_part]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.read_part
  (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let o ← response.unpacked b
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some x => ok (core.result.Result.Ok x)

/-- [ogive::session::{ogive::session::Session}::unsealed]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.unsealed_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (seals : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seals)
  | some «at» =>
    let others ← link.partners params.Form.Three «at»
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others 0#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) seals i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v ← Slice.index_usize replies «at»
    let i1 ← params.PART
    let i2 ← i1 + 32#usize
    let i3 ← params.PART
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i3, «end» := i2 }
    let s2 ← wipe.xor s s1
    let a1 := to_slice_mut_back s2
    let seals1 := index_mut_back a1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others 1#usize
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) seals1 i4
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a2)
    let v1 ← Slice.index_usize replies «at»
    let i5 ← params.PART
    let i6 ← i5 + 32#usize
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i6 }
    let s5 ← wipe.xor s3 s4
    let a3 := to_slice_mut_back1 s5
    let seals2 := index_mut_back1 a3
    ok (cont (iter1, seals2))

/-- [ogive::session::{ogive::session::Session}::unsealed]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.unsealed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (seals : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seals1) => session.Session.unsealed_loop0.body replies iter1
      seals1)
    (iter, seals)

/-- [ogive::session::{ogive::session::Session}::unsealed]: loop body 2:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.unsealed_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize) (m : alloc.vec.Vec Std.U32)
  (mask : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (wipe.Wiped (alloc.vec.Vec Std.U32))) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) m p
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) mask
        p
    let i2 ← halves.sub i i1 params.P
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) m
        p
    let m1 := index_mut_back i2
    ok (cont (iter1, m1, mask))

/-- [ogive::session::{ogive::session::Session}::unsealed]: loop 2:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.unsealed_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (m : alloc.vec.Vec Std.U32)
  (mask : wipe.Wiped (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, m1, mask1) => session.Session.unsealed_loop1_loop0.body iter1
      m1 mask1)
    (iter, m, mask)

/-- [ogive::session::{ogive::session::Session}::unsealed]: loop body 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.unsealed_loop1.body
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (seals : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (parts, out)))
  | some «at» =>
    let v ← Slice.index_usize replies «at»
    let i ← params.PART
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := i }
    let r ← session.read_part s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.digests «at»
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          c.places «at»
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) seals «at»
      let s1 ← lift (Array.to_slice a1)
      let mask ← stage.sealing a i1 s1
      let i2 ← params.HALF_Z
      let m ←
        session.Session.unsealed_loop1_loop0 { start := 0#usize, «end» := i2 }
          val mask
      let parts1 ← alloc.vec.Vec.push parts m
      let a2 ← session.Session.name self
      let s2 ← lift (Array.to_slice a2)
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) seals «at»
      let s3 ← lift (Array.to_slice a3)
      let v1 ← pack.join s2 s3
      let out1 ← alloc.vec.Vec.push out v1
      ok (cont (iter1, parts1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
          (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [ogive::session::{ogive::session::Session}::unsealed]: loop 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.unsealed_loop1
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (seals : alloc.vec.Vec (Array Std.U8 32#usize))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort)
  := do
  loop
    (fun (iter1, parts1, out1) => session.Session.unsealed_loop1.body self c
      replies seals iter1 parts1 out1)
    (iter, parts, out)

/-- [ogive::session::{ogive::session::Session}::unsealed]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.unsealed
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort)
  := do
  let i ← params.PART
  let i1 ← i + 64#usize
  let r ← coordinator.Coordinator.lengths c replies i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a := Array.repeat 32#usize 0#u8
    let seals ←
      alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
        3#usize
    let seals1 ←
      session.Session.unsealed_loop0 { start := 0#usize, «end» := 3#usize }
        replies seals
    session.Session.unsealed_loop1 { start := 0#usize, «end» := 3#usize } self
      c replies seals1 (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec
      Std.U8))) (core.convert.FromSame Abort) residual

/-- [ogive::session::{ogive::session::Session}::begin]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.begin_loop.body
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (d : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : session.Session) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session)
    session.Session)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let i ← 2#usize * g
    let v ← Slice.index_usize replies i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 32#usize }
    let i1 ← 2#usize * g
    let i2 ← i1 + 1#usize
    let v1 ← Slice.index_usize replies i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v1 { «end» := 32#usize }
    let mates ← pack.join s s1
    let i3 ← 2#usize * g
    let i4 ← 2#usize - i3
    let v2 ← Slice.index_usize replies i4
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := 32#usize, «end» := 64#usize }
    let i5 ← 2#usize * g
    let i6 ← 3#usize - i5
    let v3 ← Slice.index_usize replies i6
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v3 { start := 32#usize, «end» := 64#usize }
    let starts ← pack.join s2 s3
    let i7 ← 2#usize * g
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        c.places i7
    let i9 ← sets.only i8
    let i10 ← 2#usize * g
    let i11 ← i10 + 1#usize
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        c.places i11
    let i13 ← sets.only i12
    let group1 ← lift (i9 ||| i13)
    let f ← group.Group.form c.g
    let s4 := alloc.vec.Vec.deref mates
    let s5 := alloc.vec.Vec.deref starts
    let v4 ← pack.join s4 s5
    let s6 := alloc.vec.Vec.deref v4
    let w ← chain.begin f d group1 s6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) self.digests g
    let v5 := index_mut_back w
    ok (cont (iter1, { self with digests := v5 }))

/-- [ogive::session::{ogive::session::Session}::begin]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.begin_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (d : Array Std.U8 64#usize) :
  Result session.Session
  := do
  loop
    (fun (iter1, self1) => session.Session.begin_loop.body c replies d iter1
      self1)
    (iter, self)

/-- [ogive::session::{ogive::session::Session}::begin]:
    Source: 'ogive/src/session.rs' -/
@[reducible]
def _root_.ogive.session.Session.begin
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (d : Array Std.U8 64#usize) :
  Result session.Session
  := do
  session.Session.begin_loop { start := 0#usize, «end» := 2#usize } self c
    replies d

/-- [ogive::session::{ogive::session::Session}::finish]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.finish_loop.body
  (parts : Slice (alloc.vec.Vec Std.U32))
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  («from» : Array (Array Std.Usize 2#usize) 2#usize)
  (offset : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (long : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.U32 256#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, long))
  | some p =>
    let i ← params.HALF_Z
    let i1 ← p / i
    let pair ← Array.index_usize «from» i1
    let l ← p / 256#usize
    let i2 ← p % 256#usize
    let i3 ← Array.index_usize pair 0#usize
    let v1 ← Slice.index_usize parts i3
    let i4 ← params.HALF_Z
    let i5 ← p % i4
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i5
    let i7 ← Array.index_usize pair 1#usize
    let v2 ← Slice.index_usize parts i7
    let i8 ← params.HALF_Z
    let i9 ← p % i8
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i9
    let sum ← halves.add i6 i10 params.P
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v l
    let i11 ← Array.index_usize a i2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) offset l
    let i12 ← Array.index_usize a1 i2
    let i13 ← i11 + i12
    let i14 ← lift (core.convert.num.FromI64I32.from i13)
    let i15 ← response.residue i14
    let v3 ← halves.add sum i15 params.P
    let i16 ← params.P / 4#u32
    let b : Bool ←
      if v3 > i16
      then do
           let i17 ← params.P / 4#u32
           let i18 ← params.P - i17
           ok (v3 < i18)
      else ok false
    let i17 ← lift (core.convert.num.FromUsizeBool.from b)
    let long1 ← long + i17
    let i18 ← params.P / 2#u32
    let i19 ←
      if v3 > i18
      then
        do
        let i20 ← lift (UScalar.hcast .I32 v3)
        let i21 ← lift (UScalar.hcast .I32 params.P)
        i20 - i21
      else ok (UScalar.hcast .I32 v3)
    let i20 ← mldsa.ring.from_signed i19
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let a3 ← Array.update a2 i2 i20
    let v4 := index_mut_back a3
    ok (cont (iter1, v4, long1))

/-- [ogive::session::{ogive::session::Session}::finish]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.finish_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U32))
  (v : alloc.vec.Vec (Array Std.I32 256#usize))
  («from» : Array (Array Std.Usize 2#usize) 2#usize)
  (offset : alloc.vec.Vec (Array Std.I32 256#usize))
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (long : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, z1, long1) => session.Session.finish_loop.body parts v «from»
      offset iter1 z1 long1)
    (iter, z, long)

/-- [ogive::session::{ogive::session::Session}::finish]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.finish
  (self : session.Session) (c : coordinator.Coordinator)
  (parts : Slice (alloc.vec.Vec Std.U32))
  (showings : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (session.Next × coordinator.Coordinator)
  := do
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Place)
      self.stage self.called
  let f ← group.Group.form c.g
  let «from» ← halves.sources f
  let offset ← rime.parts.offset 65#u8 x.pick.offset
  let a := Array.repeat 256#usize 0#u32
  let z ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.L1
  let i ← params.HALF_Z
  let i1 ← 2#usize * i
  let (z1, long) ←
    session.Session.finish_loop { start := 0#usize, «end» := i1 } parts 
      x.shift «from» offset z 0#usize
  if long >= 160#usize
  then
    let b ← alloc.vec.Vec.is_empty Global showings
    if b
    then
      let i2 ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
      let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
      let s ← lift (Array.to_slice x.pick.ctilde)
      let s1 := alloc.vec.Vec.deref z1
      let s2 := alloc.vec.Vec.deref x.pick.w1
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
      let (made, s4) ← mldsa.verify.PublicKey.assemble c.g.public s s1 s2 s3
      let (sig1, good) ←
        if made
        then
          do
          let s5 := alloc.vec.Vec.deref c.g.pk
          let s6 := alloc.vec.Vec.deref self.ctx
          let s7 := alloc.vec.Vec.deref self.msg
          let sig2 := deref_mut_back s4
          let s8 := alloc.vec.Vec.deref sig2
          let good1 ← ext.verify_stock s5 s6 s7 s8
          ok (sig2, good1)
        else let sig2 := deref_mut_back s4
             ok (sig2, false)
      let b1 ← alloc.vec.Vec.is_empty Global showings
      let c1 ←
        if b1
        then
          do
          let i3 ← x.k + 1#usize
          let (v, _) ←
            alloc.vec.Vec.split_off core.core.clone.CloneGlobal self.attempts
              i3
          coordinator.Coordinator.put_back c v
        else
          do
          let s5 := alloc.vec.Vec.deref self.attempts
          let b2 ← coordinator.Coordinator.keeps c s5
          if b2
          then
            let i3 ← x.k + 1#usize
            let (v, _) ←
              alloc.vec.Vec.split_off core.core.clone.CloneGlobal self.attempts
                i3
            coordinator.Coordinator.put_back c v
          else ok c
      if good
      then ok (session.Next.Released (some sig1) showings, c1)
      else ok (session.Next.Released none showings, c1)
    else let a1 ← session.Session.name self
         ok (session.Next.Spent a1, c)
  else
    let i2 ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
    let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let s ← lift (Array.to_slice x.pick.ctilde)
    let s1 := alloc.vec.Vec.deref z1
    let s2 := alloc.vec.Vec.deref x.pick.w1
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
    let (made, s4) ← mldsa.verify.PublicKey.assemble c.g.public s s1 s2 s3
    let (sig1, good) ←
      if made
      then
        do
        let s5 := alloc.vec.Vec.deref c.g.pk
        let s6 := alloc.vec.Vec.deref self.ctx
        let s7 := alloc.vec.Vec.deref self.msg
        let sig2 := deref_mut_back s4
        let s8 := alloc.vec.Vec.deref sig2
        let good1 ← ext.verify_stock s5 s6 s7 s8
        ok (sig2, good1)
      else let sig2 := deref_mut_back s4
           ok (sig2, false)
    let b ← alloc.vec.Vec.is_empty Global showings
    let c1 ←
      if b
      then
        do
        let i3 ← x.k + 1#usize
        let (v, _) ←
          alloc.vec.Vec.split_off core.core.clone.CloneGlobal self.attempts i3
        coordinator.Coordinator.put_back c v
      else
        do
        let s5 := alloc.vec.Vec.deref self.attempts
        let b1 ← coordinator.Coordinator.keeps c s5
        if b1
        then
          let i3 ← x.k + 1#usize
          let (v, _) ←
            alloc.vec.Vec.split_off core.core.clone.CloneGlobal self.attempts
              i3
          coordinator.Coordinator.put_back c v
        else ok c
    if good
    then ok (session.Next.Released (some sig1) showings, c1)
    else ok (session.Next.Released none showings, c1)

/-- [ogive::session::{ogive::session::Session}::passed]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.passed_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 16#usize) (p : session.Plan)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec coordinator.Opened) (v3 : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (v4 : alloc.vec.Vec session.Place) (i1 : Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (v6 : alloc.vec.Vec Std.U8)
  (g : group.Group) (i2 : Std.U16) (v7 : alloc.vec.Vec Std.U16)
  (v8 : alloc.vec.Vec coordinator.Known)
  (v9 : alloc.vec.Vec coordinator.Opened)
  (v10 : alloc.vec.Vec (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice Std.U8)
  («at» : Array Std.Usize 2#usize) (form : params.Form)
  (head : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
    ((core.result.Result session.Next Abort) × coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    if p.slots > 0#usize
    then
      let s := alloc.vec.Vec.deref parts
      let (n, c) ←
        session.Session.finish
          {
            gid := a,
            pool := a1,
            plan := p,
            ctx := v,
            msg := v1,
            mu := a2,
            d1 := a3,
            attempts := v2,
            awaits := session.Awaits.Call,
            coin := v3,
            done := i,
            stage := v4,
            called := i1,
            digests := v5,
            taken := v6
          }
          { g, set := i2, places := v7, pools := v8, free := v9, named := v10 }
          s out
      ok (done (core.result.Result.Ok n, c))
    else
      ok (done (core.result.Result.Ok (session.Next.Call
        {
          gid := a,
          pool := a1,
          plan := p,
          ctx := v,
          msg := v1,
          mu := a2,
          d1 := a3,
          attempts := v2,
          awaits := session.Awaits.Call,
          coin := v3,
          done := i,
          stage := v4,
          called := i1,
          digests := v5,
          taken := v6
        } out),
        { g, set := i2, places := v7, pools := v8, free := v9, named := v10 }))
  | some m =>
    let g1 ← m / 2#usize
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v5 g1
    let i3 ← 64#usize * g1
    let i4 ← 64#usize - i3
    let i5 ← 64#usize * g1
    let i6 ← 128#usize - i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) keys { start := i4, «end» := i6 }
    let «show» ← chain.show form a4 s
    let s1 := alloc.vec.Vec.deref head
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) «show» ()
    let v11 ← pack.join s1 s2
    let out1 ← alloc.vec.Vec.push out v11
    if p.slots > 0#usize
    then
      let i7 ← 32#usize * m
      let i8 ← m + 1#usize
      let i9 ← 32#usize * i8
      let taken ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v6 { start := i7, «end» := i9 }
      let a5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v5 g1
      let i10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v7
          m
      let x ← chain.slot_pad form a5 «show» i10 taken
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let v12 ← Slice.index_usize replies m
      let i11 ← Array.index_usize «at» g1
      let i12 ← Array.index_usize «at» g1
      let i13 ← params.PART
      let i14 ← i12 + i13
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v12 { start := i11, «end» := i14 }
      let s5 ← wipe.xor s3 s4
      let v13 := deref_mut_back s5
      let s6 := alloc.vec.Vec.deref v13
      let o1 ← response.unpacked s6
      match o1 with
      | none =>
        ok (done (core.result.Result.Err Abort.Nobody,
          { g, set := i2, places := v7, pools := v8, free := v9, named := v10 }))
      | some part =>
        let parts1 ← alloc.vec.Vec.push parts part
        ok (cont (iter1, out1, parts1))
    else ok (cont (iter1, out1, parts))

/-- [ogive::session::{ogive::session::Session}::passed]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.passed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 16#usize) (p : session.Plan) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec coordinator.Opened)
  (v3 : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v4 : alloc.vec.Vec session.Place) (i1 : Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (v6 : alloc.vec.Vec Std.U8)
  (g : group.Group) (i2 : Std.U16) (v7 : alloc.vec.Vec Std.U16)
  (v8 : alloc.vec.Vec coordinator.Known)
  (v9 : alloc.vec.Vec coordinator.Opened)
  (v10 : alloc.vec.Vec (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice Std.U8)
  («at» : Array Std.Usize 2#usize) (form : params.Form)
  (head : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, out1, parts1) => session.Session.passed_loop.body a a1 p v v1
      a2 a3 v2 v3 i v4 i1 v5 v6 g i2 v7 v8 v9 v10 replies keys «at» form head
      iter1 out1 parts1)
    (iter, out, parts)

/-- [ogive::session::{ogive::session::Session}::passed]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.passed
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice Std.U8)
  («at» : Array Std.Usize 2#usize) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  let form ← group.Group.form c.g
  let a ← session.Session.name self
  let s ← lift (Array.to_slice a)
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Place)
      self.stage self.called
  let i ← lift (UScalar.cast .U8 p.k)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let head ← pack.join s s1
  session.Session.passed_loop { start := 0#usize, «end» := 4#usize } 
    self.gid self.pool self.plan self.ctx self.msg self.mu self.d1
    self.attempts self.coin self.done self.stage self.called self.digests
    self.taken c.g c.set c.places c.pools c.free c.named replies keys «at» form
    head (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U32))

/-- [ogive::session::{ogive::session::Session}::follow]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.follow_loop0.body
  (form : params.Form) (bits : Array Std.U8 4#usize) (shown : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (used : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session ×
    (Array Std.Usize 2#usize)) (session.Session × (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, used))
  | some g =>
    let i ← 2#usize * g
    let i1 ← Array.index_usize bits i
    let far ←
      if i1 = 1#u8
      then
        do
        let i2 ← 64#usize * g
        let i3 ← 64#usize - i2
        let i4 ← 64#usize * g
        let i5 ← 128#usize - i4
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) shown
            { start := i3, «end» := i5 }
        alloc.slice.Slice.to_vec core.clone.CloneU8 s
      else alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.digests g
    let i2 ← 2#usize * g
    let i3 ← Array.index_usize bits i2
    let s := alloc.vec.Vec.deref far
    let w ← chain.next form a i3 s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) self.digests g
    let i4 ← 2#usize * g
    let i5 ← Array.index_usize bits i4
    let i6 ← lift (core.convert.num.FromUsizeU8.from i5)
    let i7 ← Array.index_usize used g
    let i8 ← i7 + i6
    let a1 ← Array.update used g i8
    let v := index_mut_back w
    ok (cont (iter1, { self with digests := v }, a1))

/-- [ogive::session::{ogive::session::Session}::follow]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.follow_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (form : params.Form) (bits : Array Std.U8 4#usize) (shown : Slice Std.U8)
  (used : Array Std.Usize 2#usize) :
  Result (session.Session × (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, self1, used1) => session.Session.follow_loop0.body form bits
      shown iter1 self1 used1)
    (iter, self, used)

/-- [ogive::session::{ogive::session::Session}::follow]: loop body 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.follow_loop1.body
  (form : params.Form) (bits : Array Std.U8 4#usize) (shown : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (used : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Session ×
    (Array Std.Usize 2#usize)) (session.Session × (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, used))
  | some g =>
    let i ← 2#usize * g
    let i1 ← Array.index_usize bits i
    let far ←
      if i1 = 1#u8
      then
        do
        let i2 ← 64#usize * g
        let i3 ← 64#usize - i2
        let i4 ← 64#usize * g
        let i5 ← 128#usize - i4
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) shown
            { start := i3, «end» := i5 }
        alloc.slice.Slice.to_vec core.clone.CloneU8 s
      else alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.digests g
    let i2 ← 2#usize * g
    let i3 ← Array.index_usize bits i2
    let s := alloc.vec.Vec.deref far
    let w ← chain.next form a i3 s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) self.digests g
    let i4 ← 2#usize * g
    let i5 ← Array.index_usize bits i4
    let i6 ← lift (core.convert.num.FromUsizeU8.from i5)
    let i7 ← Array.index_usize used g
    let i8 ← i7 + i6
    let a1 ← Array.update used g i8
    let v := index_mut_back w
    ok (cont (iter1, { self with digests := v }, a1))

/-- [ogive::session::{ogive::session::Session}::follow]: loop 1:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.follow_loop1
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (form : params.Form) (bits : Array Std.U8 4#usize) (shown : Slice Std.U8)
  (used : Array Std.Usize 2#usize) :
  Result (session.Session × (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, self1, used1) => session.Session.follow_loop1.body form bits
      shown iter1 self1 used1)
    (iter, self, used)

/-- [ogive::session::{ogive::session::Session}::follow]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.follow
  (self : session.Session) (form : params.Form) (bits : Array Std.U8 4#usize)
  (shown : Slice Std.U8) (used : Array Std.Usize 2#usize) :
  Result (session.End × session.Session × (Array Std.Usize 2#usize))
  := do
  let i ← Array.index_usize bits 0#usize
  let i1 ← Array.index_usize bits 1#usize
  if i != i1
  then ok (session.End.Differ, self, used)
  else
    let i2 ← Array.index_usize bits 2#usize
    let i3 ← Array.index_usize bits 3#usize
    if i2 != i3
    then ok (session.End.Differ, self, used)
    else
      let i4 ← Array.index_usize bits 0#usize
      if i4 = 1#u8
      then
        let i5 ← Array.index_usize bits 2#usize
        if i5 = 1#u8
        then ok (session.End.Pass, self, used)
        else
          let (self1, used1) ←
            session.Session.follow_loop0 { start := 0#usize, «end» := 2#usize }
              self form bits shown used
          if self1.plan.slots > 0#usize
          then
            let i6 ← Array.index_usize used1 0#usize
            if i6 = self1.plan.slots
            then ok (session.End.Full, self1, used1)
            else
              let i7 ← Array.index_usize used1 1#usize
              if i7 = self1.plan.slots
              then ok (session.End.Full, self1, used1)
              else ok (session.End.Miss, self1, used1)
          else ok (session.End.Miss, self1, used1)
      else
        let (self1, used1) ←
          session.Session.follow_loop1 { start := 0#usize, «end» := 2#usize }
            self form bits shown used
        if self1.plan.slots > 0#usize
        then
          let i5 ← Array.index_usize used1 0#usize
          if i5 = self1.plan.slots
          then ok (session.End.Full, self1, used1)
          else
            let i6 ← Array.index_usize used1 1#usize
            if i6 = self1.plan.slots
            then ok (session.End.Full, self1, used1)
            else ok (session.End.Miss, self1, used1)
        else ok (session.End.Miss, self1, used1)

/-- [ogive::session::{ogive::session::Session}::bodies]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.bodies_loop.body
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (flags : Std.Usize)
  (keys : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : Array Std.U8 4#usize) (shown : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    4#usize) × (alloc.vec.Vec Std.U8)) ((Array Std.U8 4#usize) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, shown))
  | some «at» =>
    let i ← 32#usize * «at»
    let i1 ← «at» + 1#usize
    let i2 ← 32#usize * i1
    let taken ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.taken { start := i, «end» := i2 }
    let f ← group.Group.form c.g
    let i3 ← «at» / 2#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.digests i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        c.places «at»
    let pad ← chain.body_pad f a i4 taken
    let i5 ← Array.index_usize pad 0#usize
    let v ← Slice.index_usize replies «at»
    let i6 ← m / 8#usize
    let i7 ← flags + i6
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i7
    let i9 ← m % 8#usize
    let i10 ← i8 >>> i9
    let i11 ← lift (i5 ^^^ i10)
    let i12 ← lift (i11 &&& 1#u8)
    let a1 ← Array.update bits «at» i12
    let i13 ← 32#usize * «at»
    let i14 ← «at» + 1#usize
    let i15 ← 32#usize * i14
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) shown { start := i13, «end» := i15 }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) pad
        { start := 1#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let shown1 := index_mut_back s2
    let i16 ← 32#usize * «at»
    let i17 ← «at» + 1#usize
    let i18 ← 32#usize * i17
    let (s3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) shown1 { start := i16, «end» := i18 }
    let v1 ← Slice.index_usize replies «at»
    let i19 ← 32#usize * m
    let i20 ← keys + i19
    let i21 ← m + 1#usize
    let i22 ← 32#usize * i21
    let i23 ← keys + i22
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i20, «end» := i23 }
    let s5 ← wipe.xor s3 s4
    let shown2 := index_mut_back1 s5
    ok (cont (iter1, a1, shown2))

/-- [ogive::session::{ogive::session::Session}::bodies]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.bodies_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (flags : Std.Usize) (keys : Std.Usize) (m : Std.Usize)
  (bits : Array Std.U8 4#usize) (shown : alloc.vec.Vec Std.U8) :
  Result ((Array Std.U8 4#usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bits1, shown1) => session.Session.bodies_loop.body self c
      replies flags keys m iter1 bits1 shown1)
    (iter, bits, shown)

/-- [ogive::session::{ogive::session::Session}::bodies]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.bodies
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (flags : Std.Usize)
  (keys : Std.Usize) (m : Std.Usize) :
  Result ((Array Std.U8 4#usize) × (alloc.vec.Vec Std.U8))
  := do
  let bits := Array.repeat 4#usize 0#u8
  let shown ← alloc.vec.from_elem core.clone.CloneU8 0#u8 128#usize
  session.Session.bodies_loop { start := 0#usize, «end» := 4#usize } self c
    replies flags keys m bits shown

/-- [ogive::session::{ogive::session::Session}::flagged]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.flagged_loop.body
  (c : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8))
  (s : Std.Usize) (flags : Std.Usize) (keys : Std.Usize)
  (self : session.Session) (used : Array Std.Usize 2#usize) (m : Std.Usize)
  («end» : session.End) (shown : alloc.vec.Vec Std.U8) :
  Result (ControlFlow (session.Session × (Array Std.Usize 2#usize) × Std.Usize
    × session.End × (alloc.vec.Vec Std.U8)) (session.Session ×
    coordinator.Coordinator × (Array Std.Usize 2#usize) × Std.Usize ×
    session.End × (alloc.vec.Vec Std.U8)))
  := do
  if m < s
  then
    let b ← session.End.Insts.CoreCmpPartialEqEnd.eq «end» session.End.Miss
    if b
    then
      let (bits, opened) ← session.Session.bodies self c replies flags keys m
      let f ← group.Group.form c.g
      let s1 := alloc.vec.Vec.deref opened
      let (end1, self1, used1) ← session.Session.follow self f bits s1 used
      let m1 ← m + 1#usize
      ok (cont (self1, used1, m1, end1, opened))
    else ok (done (self, c, used, m, «end», shown))
  else ok (done (self, c, used, m, «end», shown))

/-- [ogive::session::{ogive::session::Session}::flagged]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.flagged_loop
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (s : Std.Usize) (flags : Std.Usize)
  (keys : Std.Usize) (used : Array Std.Usize 2#usize) (m : Std.Usize)
  («end» : session.End) (shown : alloc.vec.Vec Std.U8) :
  Result (session.Session × coordinator.Coordinator × (Array Std.Usize 2#usize)
    × Std.Usize × session.End × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (self1, used1, m1, end1, shown1) => session.Session.flagged_loop.body
      c replies s flags keys self1 used1 m1 end1 shown1)
    (self, used, m, «end», shown)

/-- [ogive::session::{ogive::session::Session}::flagged]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.flagged
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.len self.stage
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.digests 0#usize
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a self.d1
  let flags ← if b
              then ok 64#usize
              else ok 0#usize
  let i ← core.num.Usize.div_ceil s 8#usize
  let keys ← flags + i
  let i1 ← core.num.Usize.div_ceil s 8#usize
  let i2 ← flags + i1
  let i3 ← 32#usize * s
  let slots ← i2 + i3
  let i4 ← params.PART
  let i5 ← i4 * self.plan.slots
  let i6 ← slots + i5
  let r ← coordinator.Coordinator.lengths c replies i6
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Coordinator.flags replies flags s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (self1, c1) ←
        if flags > 0#usize
        then
          do
          let s1 := alloc.vec.Vec.deref self.coin
          let a1 ← list.opened c.g self.d1 s1
          let self2 ← session.Session.begin self c replies a1
          ok (self2, c)
        else ok (self, c)
      let used := Array.repeat 2#usize 0#usize
      let (self2, c2, used1, m, «end», shown) ←
        session.Session.flagged_loop self1 c1 replies s flags keys used 0#usize
          session.End.Miss (alloc.vec.Vec.new Std.U8)
      match «end» with
      | session.End.Miss =>
        let v ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) 4#usize
        session.Session.test self2 c2 v
      | session.End.Differ => ok (core.result.Result.Err Abort.Nobody, c2)
      | session.End.Full =>
        let a1 ← session.Session.name self2
        ok (core.result.Result.Ok (session.Next.Spent a1), c2)
      | session.End.Pass =>
        let i7 ← m - 1#usize
        let s1 := alloc.vec.Vec.deref shown
        let i8 ← Array.index_usize used1 0#usize
        let i9 ← params.PART
        let i10 ← i9 * i8
        let i11 ← slots + i10
        let i12 ← Array.index_usize used1 1#usize
        let i13 ← params.PART
        let i14 ← i13 * i12
        let i15 ← slots + i14
        session.Session.passed { self2 with called := i7 } c2 replies s1
          (Array.make 2#usize [ i11, i15 ])
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          session.Next (core.convert.FromSame Abort) residual
      ok (r2, c)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Next (core.convert.FromSame Abort) residual
    ok (r1, c)

/-- [ogive::session::{ogive::session::Session}::step]: loop body 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop_body]
def _root_.ogive.session.Session.step_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 16#usize) (p : session.Plan)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec coordinator.Opened) (a4 : session.Awaits)
  (v3 : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v4 : alloc.vec.Vec session.Place) (i1 : Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (v6 : alloc.vec.Vec Std.U8)
  (t : describe.Terms) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v8 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v9 : alloc.vec.Vec Std.U8)
  (a8 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a9 : Array Std.U64 64#usize) (i2 : Std.U16) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec coordinator.Known)
  (v12 : alloc.vec.Vec coordinator.Opened)
  (v13 : alloc.vec.Vec (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) ((core.result.Result session.Next Abort) ×
    coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s3 := alloc.vec.Vec.deref parts
    let (n, c) ←
      session.Session.finish
        {
          gid := a,
          pool := a1,
          plan := p,
          ctx := v,
          msg := v1,
          mu := a2,
          d1 := a3,
          attempts := v2,
          awaits := a4,
          coin := v3,
          done := i,
          stage := v4,
          called := i1,
          digests := v5,
          taken := v6
        }
        {
          g :=
            {
              terms := t,
              did := a5,
              gid := a6,
              sid := a7,
              ids := v7,
              images := v8,
              a := m,
              pk := v9,
              tr := a8,
              «public» := pk,
              steering := s,
              sampler := s1,
              scale := s2,
              trials := a9
            },
          set := i2,
          places := v10,
          pools := v11,
          free := v12,
          named := v13
        } s3 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (done (core.result.Result.Ok n, c))
  | some «at» =>
    let v14 ← Slice.index_usize replies «at»
    let s3 := alloc.vec.Vec.deref v14
    let r ← session.read_part s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let parts1 ← alloc.vec.Vec.push parts val
      ok (cont (iter1, parts1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          session.Next (core.convert.FromSame Abort) residual
      ok (done (r1,
        {
          g :=
            {
              terms := t,
              did := a5,
              gid := a6,
              sid := a7,
              ids := v7,
              images := v8,
              a := m,
              pk := v9,
              tr := a8,
              «public» := pk,
              steering := s,
              sampler := s1,
              scale := s2,
              trials := a9
            },
          set := i2,
          places := v10,
          pools := v11,
          free := v12,
          named := v13
        }))

/-- [ogive::session::{ogive::session::Session}::step]: loop 0:
    Source: 'ogive/src/session.rs' -/
@[rust_loop]
def _root_.ogive.session.Session.step_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 16#usize) (p : session.Plan) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec coordinator.Opened)
  (a4 : session.Awaits) (v3 : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (v4 : alloc.vec.Vec session.Place) (i1 : Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (v6 : alloc.vec.Vec Std.U8)
  (t : describe.Terms) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v8 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v9 : alloc.vec.Vec Std.U8)
  (a8 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a9 : Array Std.U64 64#usize) (i2 : Std.U16) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec coordinator.Known)
  (v12 : alloc.vec.Vec coordinator.Opened)
  (v13 : alloc.vec.Vec (Array Std.U8 16#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, parts1) => session.Session.step_loop.body a a1 p v v1 a2 a3 v2
      a4 v3 i v4 i1 v5 v6 t a5 a6 a7 v7 v8 m v9 a8 pk s s1 s2 a9 i2 v10 v11 v12
      v13 replies iter1 parts1)
    (iter, parts)

/-- [ogive::session::{ogive::session::Session}::step]:
    Source: 'ogive/src/session.rs' -/
def _root_.ogive.session.Session.step
  (self : session.Session) (c : coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result session.Next Abort) × coordinator.Coordinator)
  := do
  let f ← group.Group.form c.g
  let three ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Three
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid c.g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused, c)
  else
    let r ← coordinator.Coordinator.pool c self.pool
    let b1 ← core.result.Result.is_err r
    if b1
    then ok (core.result.Result.Err Abort.Refused, c)
    else
      let b2 ←
        session.Awaits.Insts.CoreCmpPartialEqAwaits.eq self.awaits
          session.Awaits.List
      if b2
      then
        let (r1, self1) ← session.Session.toss self c replies
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self1.coin
          let i := Slice.len replies
          let tails ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) v i
          session.Session.test self1 c tails
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              session.Next (core.convert.FromSame Abort) residual
          ok (r2, c)
      else
        let b3 ←
          session.Awaits.Insts.CoreCmpPartialEqAwaits.eq self.awaits
            session.Awaits.Test
        if b3
        then
          if three
          then session.Session.scored self c replies
          else session.Session.flagged self c replies
        else
          if three
          then
            let r1 ← session.Session.unsealed self c replies
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (parts, showings) := val
              let s := alloc.vec.Vec.deref parts
              let (n, c1) ← session.Session.finish self c s showings
              ok (core.result.Result.Ok n, c1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  session.Next (core.convert.FromSame Abort) residual
              ok (r2, c)
          else
            let i ← params.PART
            let r1 ← coordinator.Coordinator.lengths c replies i
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              session.Session.step_loop { start := 0#usize, «end» := 4#usize }
                self.gid self.pool self.plan self.ctx self.msg self.mu 
                self.d1 self.attempts self.awaits self.coin self.done
                self.stage self.called self.digests self.taken c.g.terms
                c.g.did c.g.gid c.g.sid c.g.ids c.g.images c.g.a c.g.pk 
                c.g.tr c.g.public c.g.steering c.g.sampler c.g.scale 
                c.g.trials c.set c.places c.pools c.free c.named replies
                (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  session.Next (core.convert.FromSame Abort) residual
              ok (r2, c)

end ogive
