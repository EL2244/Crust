-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHost.Types
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::host::{rime_earned::host::State}::waits_for]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.State.waits_for (self : host.State) : Result Std.U8 := do
  match self with
  | host.State.Committed _ => ok wire.OPEN
  | host.State.Opened _ => ok wire.REFINE
  | host.State.Refined _ => ok wire.REVEAL
  | host.State.Revealed _ => ok wire.SIGN
  | host.State.Flagged _ => ok wire.RESPOND
  | host.State.Ended => ok 0#u8

/-- [rime_earned::host::{rime_earned::host::State}::needs]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.State.needs
  (self : host.State) (file1 : file.File) : Result Bool := do
  match self with
  | host.State.Committed _ => ok false
  | host.State.Opened o =>
    let a ← session.Opened.file o
    let a1 ← file.File.name file1
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
  | host.State.Refined _ => ok false
  | host.State.Revealed _ => ok false
  | host.State.Flagged _ => ok false
  | host.State.Ended => ok false

/-- [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Committed}::state]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.session.Committed.Insts.Rime_earnedHostFiled.state
  (self : session.Committed) : Result host.State := do
  ok (host.State.Committed self)

/-- Trait implementation: [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Committed}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.session.Committed.Insts.Rime_earnedHostFiled : host.Filed session.Committed
  := {
  state := session.Committed.Insts.Rime_earnedHostFiled.state
}

/-- [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Opened}::state]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.session.Opened.Insts.Rime_earnedHostFiled.state
  (self : session.Opened) : Result host.State := do
  ok (host.State.Opened self)

/-- Trait implementation: [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Opened}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.session.Opened.Insts.Rime_earnedHostFiled : host.Filed session.Opened := {
  state := session.Opened.Insts.Rime_earnedHostFiled.state
}

/-- [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Refined}::state]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.session.Refined.Insts.Rime_earnedHostFiled.state
  (self : session.Refined) : Result host.State := do
  ok (host.State.Refined self)

/-- Trait implementation: [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Refined}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.session.Refined.Insts.Rime_earnedHostFiled : host.Filed session.Refined
  := {
  state := session.Refined.Insts.Rime_earnedHostFiled.state
}

/-- [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Revealed}::state]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.session.Revealed.Insts.Rime_earnedHostFiled.state
  (self : session.Revealed) : Result host.State := do
  ok (host.State.Revealed self)

/-- Trait implementation: [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Revealed}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.session.Revealed.Insts.Rime_earnedHostFiled : host.Filed session.Revealed
  := {
  state := session.Revealed.Insts.Rime_earnedHostFiled.state
}

/-- [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Flagged}::state]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.session.Flagged.Insts.Rime_earnedHostFiled.state
  (self : session.Flagged) : Result host.State := do
  ok (host.State.Flagged self)

/-- Trait implementation: [rime_earned::host::{impl rime_earned::host::Filed for rime_earned::session::Flagged}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.session.Flagged.Insts.Rime_earnedHostFiled : host.Filed session.Flagged
  := {
  state := session.Flagged.Insts.Rime_earnedHostFiled.state
}

/-- [rime_earned::host::bound]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.bound
  (message : Option (Array Std.U8 64#usize)) («name» : Array Std.U8 64#usize) :
  Result Bool
  := do
  match message with
  | none => ok false
  | some x =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x «name»

/-- [rime_earned::host::{rime_earned::host::Gone}::spares]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Gone.spares (self : host.Gone) (s : host.Slot) : Result Bool := do
  match self with
  | host.Gone.Message gid «name» =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.gid gid
    let b1 ← if b
             then host.bound s.message «name»
             else ok false
    ok (¬ b1)
  | host.Gone.Set gid set =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.gid gid
    let b1 ← if b
             then ok (s.set = set)
             else ok false
    ok (¬ b1)
  | host.Gone.Handle account cm =>
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.cm cm
    let b1 : Bool ←
      if b
      then
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.account
          account
      else ok false
    ok (¬ b1)
  | host.Gone.Before before => ok (s.touched >= before)

/-- [rime_earned::host::{impl core::clone::Clone for rime_earned::host::Limits}::clone]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Limits.Insts.CoreCloneClone.clone
  (self : host.Limits) : Result host.Limits := do
  ok self

/-- Trait implementation: [rime_earned::host::{impl core::clone::Clone for rime_earned::host::Limits}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.host.Limits.Insts.CoreCloneClone : core.clone.Clone host.Limits := {
  clone := host.Limits.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::host::{impl core::marker::Copy for rime_earned::host::Limits}]
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.host.Limits.Insts.CoreMarkerCopy : core.marker.Copy host.Limits := {
  cloneInst := host.Limits.Insts.CoreCloneClone
}

/-- [rime_earned::host::moved]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.moved
  {N : Type} {S : Type} (FiledInst : host.Filed N) (FiledInst1 : host.Filed S)
  (result : core.result.Result (N × (alloc.vec.Vec Std.U8)) (session.Stop S)) :
  Result host.Moved
  := do
  match result with
  | core.result.Result.Ok p =>
    let (next, reply) := p
    let s ← FiledInst.state next
    ok (host.Moved.On s reply)
  | core.result.Result.Err s =>
    match s with
    | session.Stop.Stranger same =>
      let s1 ← FiledInst1.state same
      ok (host.Moved.Stays s1 (core.result.Result.Err Abort.Refused))
    | session.Stop.Wait same reply =>
      let s1 ← FiledInst1.state same
      ok (host.Moved.Stays s1 (core.result.Result.Ok reply))
    | session.Stop.Ended why => ok (host.Moved.Ended why)

/-- [rime_earned::host::message_name]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.message_name
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 102#u8, 105#u8, 108#u8, 101#u8, 100#u8 ]))
  let f ← frame.h s
  let f1 ← frame.Framed.part f ctx
  let f2 ← frame.Framed.part f1 msg
  frame.Framed.public 64#usize f2

/-- [rime_earned::host::message_bound]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.message_bound
  (row : params.Row) (request : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let o ← wire.message_named row request
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, v1) := val
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref v1
    let a ← host.message_name s s1
    ok (some a)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 64#usize) residual

/-- [rime_earned::host::found]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.found
  (a : Std.Usize) (len : Std.Usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  if a < len
  then ok (core.result.Result.Ok a)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::host::pass]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.pass
  {T : Type} (v : Slice T) (kept : Std.Usize) (a : Std.Usize) (stays : Bool) :
  Result (Std.Usize × (Slice T))
  := do
  if stays
  then
    let v1 ← if kept < a
             then core.slice.Slice.swap v kept a
             else ok v
    let kept1 ← kept + 1#usize
    ok (kept1, v1)
  else ok (kept, v)

/-- [rime_earned::host::is_file]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.is_file
  (f : file.File) (gid : Array Std.U8 64#usize) (fd : Array Std.U8 64#usize) :
  Result Bool
  := do
  let a ← file.File.impl.gid f
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a gid
  if b
  then
    let a1 ← file.File.name f
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 fd
  else ok false

/-- [rime_earned::host::file_at]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.file_at_loop.body
  (files : Slice file.File) (gid : Array Std.U8 64#usize)
  (fd : Array Std.U8 64#usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len files
  if a < i
  then
    let f ← Slice.index_usize files a
    let b ← host.is_file f gid fd
    if b
    then ok (done a)
    else let a1 ← a + 1#usize
         ok (cont a1)
  else ok (done a)

/-- [rime_earned::host::file_at]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.file_at_loop
  (files : Slice file.File) (gid : Array Std.U8 64#usize)
  (fd : Array Std.U8 64#usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => host.file_at_loop.body files gid fd a1)
    a

/-- [rime_earned::host::file_at]:
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.host.file_at
  (files : Slice file.File) (gid : Array Std.U8 64#usize)
  (fd : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  host.file_at_loop files gid fd 0#usize

/-- [rime_earned::host::names]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.names
  (m : ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
  Std.U8))) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result Bool
  := do
  let (a, v, v1) := m
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a gid
  if b
  then
    let b1 ←
      alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
        core.cmp.PartialEqU8 v ctx
    if b1
    then
      alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
        core.cmp.PartialEqU8 v1 msg
    else ok false
  else ok false

/-- [rime_earned::host::approval_at]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.approval_at_loop.body
  (messages : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
  (alloc.vec.Vec Std.U8))) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len messages
  if a < i
  then
    let t ← Slice.index_usize messages a
    let b ← host.names t gid ctx msg
    if b
    then ok (done a)
    else let a1 ← a + 1#usize
         ok (cont a1)
  else ok (done a)

/-- [rime_earned::host::approval_at]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.approval_at_loop
  (messages : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
  (alloc.vec.Vec Std.U8))) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => host.approval_at_loop.body messages gid ctx msg a1)
    a

/-- [rime_earned::host::approval_at]:
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.host.approval_at
  (messages : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
  (alloc.vec.Vec Std.U8))) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result Std.Usize
  := do
  host.approval_at_loop messages gid ctx msg 0#usize

/-- [rime_earned::host::is_set]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.is_set
  (s : ((Array Std.U8 64#usize) × Std.U64)) (gid : Array Std.U8 64#usize)
  (set : Std.U64) :
  Result Bool
  := do
  let (a, i) := s
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a gid
  if b
  then ok (i = set)
  else ok false

/-- [rime_earned::host::has_set]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.has_set_loop.body
  (sets : Slice ((Array Std.U8 64#usize) × Std.U64))
  (gid : Array Std.U8 64#usize) (set : Std.U64) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len sets
  if a < i
  then
    let p ← Slice.index_usize sets a
    let b ← host.is_set p gid set
    if b
    then ok (done a)
    else let a1 ← a + 1#usize
         ok (cont a1)
  else ok (done a)

/-- [rime_earned::host::has_set]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.has_set_loop
  (sets : Slice ((Array Std.U8 64#usize) × Std.U64))
  (gid : Array Std.U8 64#usize) (set : Std.U64) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => host.has_set_loop.body sets gid set a1)
    a

/-- [rime_earned::host::has_set]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.has_set
  (sets : Slice ((Array Std.U8 64#usize) × Std.U64))
  (gid : Array Std.U8 64#usize) (set : Std.U64) :
  Result Bool
  := do
  let a ← host.has_set_loop sets gid set 0#usize
  let i := Slice.len sets
  ok (a < i)

/-- [rime_earned::host::key_of]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.key_of (g : group.Group) : Result (Array Std.U8 128#usize) := do
  let out := Array.repeat 128#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 64#usize }
  let s1 ← lift (Array.to_slice g.did)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := 64#usize }
  let s4 ← lift (Array.to_slice g.tr)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [rime_earned::host::ration_at]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.ration_at_loop.body
  (rations : Slice ((Array Std.U8 128#usize) × Std.U64))
  (key : Array Std.U8 128#usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len rations
  if a < i
  then
    let (a1, _) ← Slice.index_usize rations a
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 key
    if b
    then let a2 ← a + 1#usize
         ok (cont a2)
    else ok (done a)
  else ok (done a)

/-- [rime_earned::host::ration_at]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.ration_at_loop
  (rations : Slice ((Array Std.U8 128#usize) × Std.U64))
  (key : Array Std.U8 128#usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => host.ration_at_loop.body rations key a1)
    a

/-- [rime_earned::host::ration_at]:
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.host.ration_at
  (rations : Slice ((Array Std.U8 128#usize) × Std.U64))
  (key : Array Std.U8 128#usize) :
  Result Std.Usize
  := do
  host.ration_at_loop rations key 0#usize

/-- [rime_earned::host::put_ration]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.put_ration
  (rations : alloc.vec.Vec ((Array Std.U8 128#usize) × Std.U64))
  (key : Array Std.U8 128#usize) (attempts : Std.U64) :
  Result (alloc.vec.Vec ((Array Std.U8 128#usize) × Std.U64))
  := do
  let s := alloc.vec.Vec.deref rations
  let «at» ← host.ration_at s key
  let i := alloc.vec.Vec.len rations
  if «at» < i
  then
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ((Array
        Std.U8 128#usize) × Std.U64)) rations «at»
    ok (index_mut_back (key, attempts))
  else alloc.vec.Vec.push rations (key, attempts)

/-- [rime_earned::host::date]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.date (seat : Array Std.U8 74#usize) : Result Std.U64 := do
  let out := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← process.SEAT
  let i1 ← i - 10#usize
  let i2 ← process.SEAT
  let i3 ← i2 - 2#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) seat
      { start := i1, «end» := i3 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes out1)

/-- [rime_earned::host::faulted]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.faulted
  (reply : core.result.Result (alloc.vec.Vec Std.U8) Abort) : Result Bool := do
  match reply with
  | core.result.Result.Ok _ => ok false
  | core.result.Result.Err a =>
    match a with
    | Abort.Malformed => ok false
    | Abort.Coordinator => ok false
    | Abort.Party _ => ok false
    | Abort.Nobody => ok false
    | Abort.Stale => ok false
    | Abort.Waited => ok false
    | Abort.Fault => ok true
    | Abort.Check => ok false
    | Abort.Refused => ok false

/-- [rime_earned::host::reply_at]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.reply_at_loop.body
  (replies : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  (filed : Array Std.U8 64#usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len replies
  if a < i
  then
    let (a1, _) ← Slice.index_usize replies a
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 filed
    if b
    then let a2 ← a + 1#usize
         ok (cont a2)
    else ok (done a)
  else ok (done a)

/-- [rime_earned::host::reply_at]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.reply_at_loop
  (replies : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  (filed : Array Std.U8 64#usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => host.reply_at_loop.body replies filed a1)
    a

/-- [rime_earned::host::reply_at]:
    Source: 'rime-earned/src/host.rs' -/
@[reducible]
def _root_.rime_earned.host.reply_at
  (replies : Slice ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)))
  (filed : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  host.reply_at_loop replies filed 0#usize

/-- [rime_earned::host::holds]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.holds
  (s : host.Slot) (account : Array Std.U8 32#usize)
  (filed : Array Std.U8 64#usize) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.account
      account
  if b
  then
    let s1 := alloc.vec.Vec.deref s.replies
    let i ← host.reply_at s1 filed
    let i1 := alloc.vec.Vec.len s.replies
    ok (i < i1)
  else ok false

/-- [rime_earned::host::awaits]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.awaits
  (s : host.Slot) (account : Array Std.U8 32#usize) (file1 : file.File) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.account
      account
  if b
  then host.State.needs s.state file1
  else ok false

/-- [rime_earned::host::waits]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.waits
  (s : host.Slot) (account : Array Std.U8 32#usize)
  («name» : Array Std.U8 64#usize) (step : Std.U8) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.cm «name»
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.account
        account
    if b1
    then let i ← host.State.waits_for s.state
         ok (i = step)
    else ok false
  else ok false

/-- [rime_earned::host::{rime_earned::host::Host}::new]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.new
  (machine : Array Std.U8 32#usize) (process1 : Array Std.U8 32#usize)
  (limits : host.Limits) :
  Result host.Host
  := do
  let process2 ← process.Process.new machine process1
  ok
    {
      process := process2,
      limits,
      callers := (alloc.vec.Vec.new host.Caller),
      slots := (alloc.vec.Vec.new host.Slot),
      messages :=
        (alloc.vec.Vec.new
          ((Array
          Std.U8
          64#usize)
          ×
          (alloc.vec.Vec
          Std.U8)
          ×
          (alloc.vec.Vec
          Std.U8))),
      sets := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.U64)),
      ended := false
    }

/-- [rime_earned::host::{rime_earned::host::Host}::process]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.impl.process (self : host.Host) : Result process.Process := do
  ok self.process

/-- [rime_earned::host::{rime_earned::host::Host}::take_up]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.take_up
  (self : host.Host) (s : signer.Signer) (date : Std.U64) :
  Result (Bool × host.Host)
  := do
  if self.ended
  then ok (false, self)
  else
    let (b, p) ← process.Process.take_up self.process s date
    ok (b, { self with process := p })

/-- [rime_earned::host::{rime_earned::host::Host}::caller]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.caller_loop.body
  (self : host.Host) (account : Array Std.U8 32#usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec host.Caller) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.callers
  if a < i
  then
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
        self.callers a
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 c.account
        account
    if b
    then let a1 ← a + 1#usize
         ok (cont a1)
    else ok (done (self.callers, a))
  else ok (done (self.callers, a))

/-- [rime_earned::host::{rime_earned::host::Host}::caller]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.caller_loop
  (self : host.Host) (account : Array Std.U8 32#usize) (a : Std.Usize) :
  Result ((alloc.vec.Vec host.Caller) × Std.Usize)
  := do
  loop
    (fun a1 => host.Host.caller_loop.body self account a1)
    a

/-- [rime_earned::host::{rime_earned::host::Host}::caller]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.caller
  (self : host.Host) (account : Array Std.U8 32#usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let (v, a) ← host.Host.caller_loop self account 0#usize
  let i := alloc.vec.Vec.len v
  host.found a i

/-- [rime_earned::host::{rime_earned::host::Host}::admit]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.admit
  (self : host.Host) (account : Array Std.U8 32#usize) :
  Result ((core.result.Result Unit Abort) × host.Host)
  := do
  let r ← host.Host.caller self account
  let b ← core.result.Result.is_ok r
  if b
  then ok (core.result.Result.Ok (), self)
  else
    let i := alloc.vec.Vec.len self.callers
    if i >= self.limits.accounts
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let v ←
        alloc.vec.Vec.push self.callers
          ({
             account,
             rations :=
               (alloc.vec.Vec.new ((Array Std.U8 128#usize) × Std.U64)),
             files := (alloc.vec.Vec.new file.File)
           } : host.Caller)
      let p ← process.Process.admit self.process account
      ok (core.result.Result.Ok (), { self with process := p, callers := v })

/-- [rime_earned::host::{rime_earned::host::Host}::grant]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.grant
  (self : host.Host) (account : Array Std.U8 32#usize)
  (gid : Array Std.U8 64#usize) (attempts : Std.U64) :
  Result ((core.result.Result Unit Abort) × host.Host)
  := do
  let r ← host.Host.caller self account
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← process.Process.group self.process gid
    let r1 ← core.option.Option.ok_or o Abort.Refused
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let key ← host.key_of val1
      let (c, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          host.Caller) self.callers val
      let v ← host.put_ration c.rations key attempts
      let v1 := index_mut_back { c with rations := v }
      ok (core.result.Result.Ok (), { self with callers := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::host::{rime_earned::host::Host}::ration]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.ration
  (self : host.Host) (a : Std.Usize) (key : Array Std.U8 128#usize) :
  Result (core.result.Result Std.U64 Abort)
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
      self.callers a
  let s := alloc.vec.Vec.deref c.rations
  let i ← host.ration_at s key
  let i1 := alloc.vec.Vec.len c.rations
  let r ← host.found i i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        128#usize) × Std.U64)) c.rations val
    ok (core.result.Result.Ok i2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U64 (core.convert.FromSame Abort) residual

/-- [rime_earned::host::{rime_earned::host::Host}::file]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.file
  (self : host.Host) (a : Std.Usize) (gid : Array Std.U8 64#usize)
  (fd : Array Std.U8 64#usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
      self.callers a
  let s := alloc.vec.Vec.deref c.files
  let i ← host.file_at s gid fd
  let c1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
      self.callers a
  let i1 := alloc.vec.Vec.len c1.files
  host.found i i1

/-- [rime_earned::host::{rime_earned::host::Host}::awaited]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.awaited_loop.body
  (self : host.Host) (account : Array Std.U8 32#usize) (file1 : file.File)
  (a : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec host.Slot) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.slots
  if a < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot)
        self.slots a
    let b ← host.awaits s account file1
    if b
    then ok (done (self.slots, a))
    else let a1 ← a + 1#usize
         ok (cont a1)
  else ok (done (self.slots, a))

/-- [rime_earned::host::{rime_earned::host::Host}::awaited]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.awaited_loop
  (self : host.Host) (account : Array Std.U8 32#usize) (file1 : file.File)
  (a : Std.Usize) :
  Result ((alloc.vec.Vec host.Slot) × Std.Usize)
  := do
  loop
    (fun a1 => host.Host.awaited_loop.body self account file1 a1)
    a

/-- [rime_earned::host::{rime_earned::host::Host}::awaited]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.awaited
  (self : host.Host) (account : Array Std.U8 32#usize) (file1 : file.File) :
  Result Bool
  := do
  let (v, a) ← host.Host.awaited_loop self account file1 0#usize
  let i := alloc.vec.Vec.len v
  ok (a < i)

/-- [rime_earned::host::{rime_earned::host::Host}::free]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.free_loop.body
  (self : host.Host) (account : Array Std.U8 32#usize)
  (files : Slice file.File) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len files
  if a < i
  then
    let f ← Slice.index_usize files a
    let b ← host.Host.awaited self account f
    if b
    then let a1 ← a + 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [rime_earned::host::{rime_earned::host::Host}::free]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.free_loop
  (self : host.Host) (account : Array Std.U8 32#usize)
  (files : Slice file.File) (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => host.Host.free_loop.body self account files a1)
    a

/-- [rime_earned::host::{rime_earned::host::Host}::free]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.free
  (self : host.Host) (account : Array Std.U8 32#usize)
  (files : Slice file.File) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let a ← host.Host.free_loop self account files 0#usize
  let i := Slice.len files
  host.found a i

/-- [rime_earned::host::{rime_earned::host::Host}::install]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.install
  (self : host.Host) (account : Array Std.U8 32#usize)
  (gid : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) × host.Host)
  := do
  let r ← host.Host.caller self account
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← process.Process.group self.process gid
    let r1 ← core.option.Option.ok_or o Abort.Refused
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← host.key_of val1
      let r2 ← host.Host.ration self val a
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ← file.File.install val1 bytes
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let fd ← file.File.name val2
          let r4 ← host.Host.file self val gid fd
          let b ← core.result.Result.is_err r4
          if b
          then
            let c ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                host.Caller) self.callers val
            let i := alloc.vec.Vec.len c.files
            if i >= self.limits.files
            then
              let c1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  host.Caller) self.callers val
              let s := alloc.vec.Vec.deref c1.files
              let r5 ← host.Host.free self account s
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (c2, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice host.Caller)
                    self.callers val
                let (_, v) ← alloc.vec.Vec.remove Global c2.files val3
                let v1 := index_mut_back { c2 with files := v }
                let (c3, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice host.Caller) v1 val
                let v2 ← alloc.vec.Vec.push c3.files val2
                let v3 := index_mut_back1 { c3 with files := v2 }
                ok (core.result.Result.Ok fd, { self with callers := v3 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Array Std.U8 64#usize) (core.convert.FromSame Abort)
                    residual
                ok (r6, self)
            else
              let (c1, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  host.Caller) self.callers val
              let v ← alloc.vec.Vec.push c1.files val2
              let v1 := index_mut_back { c1 with files := v }
              ok (core.result.Result.Ok fd, { self with callers := v1 })
          else ok (core.result.Result.Ok fd, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::host::{rime_earned::host::Host}::drop_slots]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.drop_slots_loop.body
  (gone : host.Gone) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec host.Slot) (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    host.Slot) × Std.Usize) ((alloc.vec.Vec host.Slot) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, kept))
  | some a =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot) v a
    let stays ← host.Gone.spares gone s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (kept1, s2) ← host.pass s1 kept a stays
    let v1 := deref_mut_back s2
    ok (cont (iter1, v1, kept1))

/-- [rime_earned::host::{rime_earned::host::Host}::drop_slots]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.drop_slots_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec host.Slot)
  (gone : host.Gone) (kept : Std.Usize) :
  Result ((alloc.vec.Vec host.Slot) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, kept1) => host.Host.drop_slots_loop.body gone iter1 v1
      kept1)
    (iter, v, kept)

/-- [rime_earned::host::{rime_earned::host::Host}::drop_slots]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.drop_slots
  (self : host.Host) (gone : host.Gone) : Result host.Host := do
  let i := alloc.vec.Vec.len self.slots
  let (v, kept) ←
    host.Host.drop_slots_loop { start := 0#usize, «end» := i } self.slots gone
      0#usize
  let v1 ← alloc.vec.Vec.truncate Global v kept
  ok { self with slots := v1 }

/-- [rime_earned::host::{rime_earned::host::Host}::approve_message]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.approve_message
  (self : host.Host) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result host.Host
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 ctx
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 msg
  let v2 ← alloc.vec.Vec.push self.messages (gid, v, v1)
  ok { self with messages := v2 }

/-- [rime_earned::host::{rime_earned::host::Host}::withdraw_message]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.withdraw_message_loop.body
  (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
  (alloc.vec.Vec Std.U8))) (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8))) × Std.Usize) ((alloc.vec.Vec ((Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, kept))
  | some a =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) v a
    let b ← host.names t gid ctx msg
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (kept1, s1) ← host.pass s kept a (¬ b)
    let v1 := deref_mut_back s1
    ok (cont (iter1, v1, kept1))

/-- [rime_earned::host::{rime_earned::host::Host}::withdraw_message]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.withdraw_message_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
  (alloc.vec.Vec Std.U8))) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (kept : Std.Usize) :
  Result ((alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8))) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, kept1) => host.Host.withdraw_message_loop.body gid ctx msg
      iter1 v1 kept1)
    (iter, v, kept)

/-- [rime_earned::host::{rime_earned::host::Host}::withdraw_message]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.withdraw_message
  (self : host.Host) (gid : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result host.Host
  := do
  let a ← host.message_name ctx msg
  let self1 ← host.Host.drop_slots self (host.Gone.Message gid a)
  let i := alloc.vec.Vec.len self1.messages
  let (v, kept) ←
    host.Host.withdraw_message_loop { start := 0#usize, «end» := i }
      self1.messages gid ctx msg 0#usize
  let v1 ← alloc.vec.Vec.truncate Global v kept
  ok { self1 with messages := v1 }

/-- [rime_earned::host::{rime_earned::host::Host}::approve_set]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.approve_set
  (self : host.Host) (gid : Array Std.U8 64#usize) (set : Std.U64) :
  Result host.Host
  := do
  let s := alloc.vec.Vec.deref self.sets
  let b ← host.has_set s gid set
  if b
  then ok self
  else
    let v ← alloc.vec.Vec.push self.sets (gid, set)
    ok { self with sets := v }

/-- [rime_earned::host::{rime_earned::host::Host}::withdraw_set]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.withdraw_set_loop.body
  (gid : Array Std.U8 64#usize) (set : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U64)) (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × Std.U64)) × Std.Usize) ((alloc.vec.Vec ((Array
    Std.U8 64#usize) × Std.U64)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, kept))
  | some a =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × Std.U64)) v a
    let b ← host.is_set p gid set
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (kept1, s1) ← host.pass s kept a (¬ b)
    let v1 := deref_mut_back s1
    ok (cont (iter1, v1, kept1))

/-- [rime_earned::host::{rime_earned::host::Host}::withdraw_set]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.withdraw_set_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U64))
  (gid : Array Std.U8 64#usize) (set : Std.U64) (kept : Std.Usize) :
  Result ((alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U64)) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, kept1) => host.Host.withdraw_set_loop.body gid set iter1
      v1 kept1)
    (iter, v, kept)

/-- [rime_earned::host::{rime_earned::host::Host}::withdraw_set]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.withdraw_set
  (self : host.Host) (gid : Array Std.U8 64#usize) (set : Std.U64) :
  Result host.Host
  := do
  let self1 ← host.Host.drop_slots self (host.Gone.Set gid set)
  let i := alloc.vec.Vec.len self1.sets
  let (v, kept) ←
    host.Host.withdraw_set_loop { start := 0#usize, «end» := i } self1.sets gid
      set 0#usize
  let v1 ← alloc.vec.Vec.truncate Global v kept
  ok { self1 with sets := v1 }

/-- [rime_earned::host::{rime_earned::host::Host}::sessions]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.sessions_loop.body
  (v : alloc.vec.Vec host.Slot) (account : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some a =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot) v a
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.account
        account
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [rime_earned::host::{rime_earned::host::Host}::sessions]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.sessions_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec host.Slot)
  (account : Array Std.U8 32#usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => host.Host.sessions_loop.body v account iter1
      count1)
    (iter, count)

/-- [rime_earned::host::{rime_earned::host::Host}::sessions]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.sessions
  (self : host.Host) (account : Array Std.U8 32#usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.slots
  host.Host.sessions_loop { start := 0#usize, «end» := i } self.slots account
    0#usize

/-- [rime_earned::host::{rime_earned::host::Host}::expire]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.expire
  (self : host.Host) (account : Array Std.U8 32#usize)
  (cm : Array Std.U8 64#usize) :
  Result host.Host
  := do
  host.Host.drop_slots self (host.Gone.Handle account cm)

/-- [rime_earned::host::{rime_earned::host::Host}::sweep]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.sweep
  (self : host.Host) (before : Std.U64) : Result host.Host := do
  host.Host.drop_slots self (host.Gone.Before before)

/-- [rime_earned::host::{rime_earned::host::Host}::approved_message]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.approved_message
  (self : host.Host) (gid : Array Std.U8 64#usize) (request : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let o ← process.Process.group self.process gid
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r ← group.Group.impl.row val
    let o1 ← wire.message_named r request
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref self.messages
      let (v, v1) := val1
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref v1
      let i ← host.approval_at s gid s1 s2
      let i1 := alloc.vec.Vec.len self.messages
      let r1 ← host.found i i1
      core.result.Result.ok r1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [rime_earned::host::{rime_earned::host::Host}::reveal]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.reveal
  (self : host.Host) (account : Array Std.U8 32#usize)
  (gid : Array Std.U8 64#usize) (state : session.Refined)
  (request : Slice Std.U8) :
  Result host.Moved
  := do
  let o ← host.Host.approved_message self gid request
  match o with
  | none => ok (host.Moved.Ended Abort.Refused)
  | some «at» =>
    let (a, v, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
        self.messages «at»
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref v1
    let r ← session.Refined.reveal state self.process account a s s1 request
    host.moved session.Revealed.Insts.Rime_earnedHostFiled
      session.Refined.Insts.Rime_earnedHostFiled r

/-- [rime_earned::host::{rime_earned::host::Host}::named_file]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.named_file
  (self : host.Host) (a : Std.Usize) (gid : Array Std.U8 64#usize)
  (request : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let o ← wire.file_named request
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r ← host.Host.file self a gid val
    core.result.Result.ok r
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [rime_earned::host::{rime_earned::host::Host}::approved_set]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.approved_set
  (self : host.Host) (gid : Array Std.U8 64#usize) (request : Slice Std.U8) :
  Result (Option Std.U64)
  := do
  let o ← process.Process.group self.process gid
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r ← group.Group.impl.row val
    let o1 ← wire.set_named r request
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref self.sets
      let b ← host.has_set s gid val1
      if b
      then ok (some val1)
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.U64 residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.U64 residual

/-- [rime_earned::host::{rime_earned::host::Host}::open]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.open
  (self : host.Host) (a : Std.Usize) (gid : Array Std.U8 64#usize)
  (state : session.Committed) (request : Slice Std.U8) :
  Result (host.Moved × host.Host)
  := do
  let set ← host.Host.approved_set self gid request
  let file1 ← host.Host.named_file self a gid request
  match set with
  | none =>
    ok (host.Moved.Stays (host.State.Committed state) (core.result.Result.Err
      Abort.Refused), self)
  | some set1 =>
    match file1 with
    | none =>
      ok (host.Moved.Stays (host.State.Committed state) (core.result.Result.Err
        Abort.Refused), self)
    | some file2 =>
      let caller ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
          self.callers a
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice file.File)
          caller.files file2
      let (r, p) ←
        session.Committed.open state self.process caller.account f set1 request
      let m ←
        host.moved session.Opened.Insts.Rime_earnedHostFiled
          session.Committed.Insts.Rime_earnedHostFiled r
      ok (m, { self with process := p })

/-- [rime_earned::host::{rime_earned::host::Host}::step]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.step
  (self : host.Host) (a : Std.Usize) (gid : Array Std.U8 64#usize)
  (state : host.State) (request : Slice Std.U8) :
  Result (host.Moved × host.Host)
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
      self.callers a
  match state with
  | host.State.Committed x => host.Host.open self a gid x request
  | host.State.Opened x =>
    let a1 ← session.Opened.file x
    let r ← host.Host.file self a gid a1
    match r with
    | core.result.Result.Ok file1 =>
      let c1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
          self.callers a
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice file.File)
          c1.files file1
      let r1 ← session.Opened.refine x self.process c.account f request
      let m ←
        host.moved session.Refined.Insts.Rime_earnedHostFiled
          session.Opened.Insts.Rime_earnedHostFiled r1
      ok (m, self)
    | core.result.Result.Err why => ok (host.Moved.Ended why, self)
  | host.State.Refined x =>
    let m ← host.Host.reveal self c.account gid x request
    ok (m, self)
  | host.State.Revealed x =>
    let r ← session.Revealed.sign x self.process c.account request
    let m ←
      host.moved session.Flagged.Insts.Rime_earnedHostFiled
        session.Revealed.Insts.Rime_earnedHostFiled r
    ok (m, self)
  | host.State.Flagged x =>
    let (r, p) ← session.Flagged.respond x self.process c.account request
    let m ←
      host.moved session.Flagged.Insts.Rime_earnedHostFiled
        session.Flagged.Insts.Rime_earnedHostFiled r
    ok (m, { self with process := p })
  | host.State.Ended => ok (host.Moved.Ended Abort.Refused, self)

/-- [rime_earned::host::{rime_earned::host::Host}::commit]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.commit
  (self : host.Host) (a : Std.Usize) (gid : Array Std.U8 64#usize)
  (fresh : Array Std.U8 48#usize) (now : Std.U64) (request : Slice Std.U8)
  (filed : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × host.Host)
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Caller)
      self.callers a
  let o ← process.Process.group self.process gid
  let r ← core.option.Option.ok_or o Abort.Refused
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← group.Group.impl.row val
    let attempts ← lift (UScalar.cast .U64 r1.k)
    let key ← host.key_of val
    let r2 ← host.Host.ration self a key
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r3 ← process.Process.seat self.process gid
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i ← host.date val2
        if now <= i
        then ok (core.result.Result.Err Abort.Refused, self)
        else
          let i1 ← host.Host.sessions self c.account
          if i1 >= self.limits.sessions
          then ok (core.result.Result.Err Abort.Refused, self)
          else
            if val1 < attempts
            then ok (core.result.Result.Err Abort.Refused, self)
            else
              let (c1, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  host.Caller) self.callers a
              let i2 ← val1 - attempts
              let v ← host.put_ration c1.rations key i2
              let (r4, p) ←
                session.Process.commit self.process c.account fresh request
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (state, reply) := val3
                let cm ← session.Committed.handle state
                let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 reply
                let y ←
                  lift (Std.Array.to_slice (Array.make 1#usize [ (filed, v1) ]
                    : Array ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
                    1#usize))
                let ret := alloc.slice.Slice.into_vec y
                let v2 ←
                  alloc.vec.Vec.push self.slots
                    ({
                       account := c.account,
                       gid,
                       cm,
                       touched := now,
                       set := 0#u64,
                       message := none,
                       state := (host.State.Committed state),
                       replies := ret
                     } : host.Slot)
                let v3 := index_mut_back { c1 with rations := v }
                ok (core.result.Result.Ok reply,
                  { self with process := p, callers := v3, slots := v2 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v1 := index_mut_back { c1 with rations := v }
                ok (r5, { self with process := p, callers := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r4, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::host::{rime_earned::host::Host}::end]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.end (self : host.Host) : Result host.Host := do
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 32#usize 0#u8
  let p ← process.Process.new a1 a
  ok
    {
      self
        with
        process := p,
        limits := { self.limits with accounts := 0#usize },
        callers := (alloc.vec.Vec.new host.Caller),
        slots := (alloc.vec.Vec.new host.Slot),
        ended := true
    }

/-- [rime_earned::host::{rime_earned::host::Host}::note]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.note
  (self : host.Host) («at» : Std.Usize) (step : Std.U8)
  (request : Slice Std.U8) :
  Result host.Host
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot)
      self.slots «at»
  let o ← process.Process.group self.process s.gid
  match o with
  | none => ok self
  | some g =>
    if step = wire.OPEN
    then
      let r ← group.Group.impl.row g
      let o1 ← wire.set_named r request
      let i ← lift (core.option.Option.unwrap_or o1 0#u64)
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          host.Slot) self.slots «at»
      let v := index_mut_back { s1 with set := i }
      ok { self with slots := v }
    else
      if step = wire.REVEAL
      then
        let r ← group.Group.impl.row g
        let o1 ← host.message_bound r request
        let (s1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            host.Slot) self.slots «at»
        let v := index_mut_back { s1 with message := o1 }
        ok { self with slots := v }
      else ok self

/-- [rime_earned::host::{rime_earned::host::Host}::waiting]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.waiting_loop.body
  (self : host.Host) (account : Array Std.U8 32#usize)
  («name» : Array Std.U8 64#usize) (step : Std.U8) (a : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec host.Slot) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.slots
  if a < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot)
        self.slots a
    let b ← host.waits s account «name» step
    if b
    then ok (done (self.slots, a))
    else let a1 ← a + 1#usize
         ok (cont a1)
  else ok (done (self.slots, a))

/-- [rime_earned::host::{rime_earned::host::Host}::waiting]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.waiting_loop
  (self : host.Host) (account : Array Std.U8 32#usize)
  («name» : Array Std.U8 64#usize) (step : Std.U8) (a : Std.Usize) :
  Result ((alloc.vec.Vec host.Slot) × Std.Usize)
  := do
  loop
    (fun a1 => host.Host.waiting_loop.body self account «name» step a1)
    a

/-- [rime_earned::host::{rime_earned::host::Host}::waiting]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.waiting
  (self : host.Host) (account : Array Std.U8 32#usize)
  («name» : Array Std.U8 64#usize) (step : Std.U8) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let (v, a) ← host.Host.waiting_loop self account «name» step 0#usize
  let i := alloc.vec.Vec.len v
  host.found a i

/-- [rime_earned::host::{rime_earned::host::Host}::stored]: loop body 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop_body]
def _root_.rime_earned.host.Host.stored_loop.body
  (self : host.Host) (account : Array Std.U8 32#usize)
  (filed : Array Std.U8 64#usize) (a : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec host.Slot) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.slots
  if a < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot)
        self.slots a
    let b ← host.holds s account filed
    if b
    then ok (done (self.slots, a))
    else let a1 ← a + 1#usize
         ok (cont a1)
  else ok (done (self.slots, a))

/-- [rime_earned::host::{rime_earned::host::Host}::stored]: loop 0:
    Source: 'rime-earned/src/host.rs' -/
@[rust_loop]
def _root_.rime_earned.host.Host.stored_loop
  (self : host.Host) (account : Array Std.U8 32#usize)
  (filed : Array Std.U8 64#usize) (a : Std.Usize) :
  Result ((alloc.vec.Vec host.Slot) × Std.Usize)
  := do
  loop
    (fun a1 => host.Host.stored_loop.body self account filed a1)
    a

/-- [rime_earned::host::{rime_earned::host::Host}::stored]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.stored
  (self : host.Host) (account : Array Std.U8 32#usize)
  (filed : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let (v, a) ← host.Host.stored_loop self account filed 0#usize
  let i := alloc.vec.Vec.len v
  if a = i
  then ok none
  else
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice host.Slot) v a
    let s1 := alloc.vec.Vec.deref s.replies
    let i1 ← host.reply_at s1 filed
    let (_, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × (alloc.vec.Vec Std.U8))) s.replies i1
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
    ok (some v2)

/-- [rime_earned::host::{rime_earned::host::Host}::request]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.request
  (self : host.Host) (account : Array Std.U8 32#usize)
  (fresh : Array Std.U8 48#usize) (now : Std.U64) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × host.Host)
  := do
  let r ← host.Host.caller self account
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← wire.head request
    let r1 ← core.option.Option.ok_or o Abort.Malformed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (step, «name») := val1
      let i := Slice.len request
      if i > self.limits.bytes
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        let s ←
          lift (Array.to_slice
            (Array.make 5#usize [ 102#u8, 105#u8, 108#u8, 101#u8, 100#u8 ]))
        let f ← frame.h s
        let f1 ← frame.Framed.part f request
        let filed ← frame.Framed.public 64#usize f1
        let o1 ← host.Host.stored self account filed
        match o1 with
        | none =>
          if step = wire.COMMIT
          then
            let (reply, self1) ←
              host.Host.commit self val «name» fresh now request filed
            let b ← host.faulted reply
            if b
            then let self2 ← host.Host.end self1
                 ok (reply, self2)
            else ok (reply, self1)
          else
            let r2 ← host.Host.waiting self account «name» step
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (s1, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  host.Slot) self.slots val2
              let (state, s2) := core.mem.replace s1.state host.State.Ended
              let v := index_mut_back { s1 with state := s2 }
              let s3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  host.Slot) v val2
              let (m, self1) ←
                host.Host.step { self with slots := v } val s3.gid state
                  request
              let (self2, state1, reply) ←
                match m with
                | host.Moved.On state2 reply1 =>
                  do
                  let (s4, index_mut_back1) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice host.Slot)
                      self1.slots val2
                  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 reply1
                  let v2 ← alloc.vec.Vec.push s4.replies (filed, v1)
                  let v3 := index_mut_back1 { s4 with replies := v2 }
                  let (s5, index_mut_back2) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice host.Slot) v3 val2
                  let v4 := index_mut_back2 { s5 with touched := now }
                  let self3 ←
                    host.Host.note { self1 with slots := v4 } val2 step request
                  ok (self3, state2, core.result.Result.Ok reply1)
                | host.Moved.Stays state2 reply1 => ok (self1, state2, reply1)
                | host.Moved.Ended why =>
                  ok (self1, host.State.Ended, core.result.Result.Err why)
              let (s4, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  host.Slot) self2.slots val2
              let b ← host.faulted reply
              if b
              then
                let v1 := index_mut_back1 { s4 with state := state1 }
                let self3 ← host.Host.end { self2 with slots := v1 }
                ok (reply, self3)
              else
                let v1 := index_mut_back1 { s4 with state := state1 }
                ok (reply, { self2 with slots := v1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let reply ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (reply, self)
        | some reply => ok (core.result.Result.Ok reply, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let reply ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (reply, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reply ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (reply, self)

/-- [rime_earned::host::{rime_earned::host::Host}::ended]:
    Source: 'rime-earned/src/host.rs' -/
def _root_.rime_earned.host.Host.impl.ended (self : host.Host) : Result Bool := do
  ok self.ended

end rime_earned
