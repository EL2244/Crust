-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Group
import Rust.AllLive.Funs.Pack
import Rust.AllLive.Funs.Padded
import Rust.AllLive.Funs.Params
import Rust.AllLive.Funs.Steer
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::coordinator::misfit]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.misfit_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    if first = 0#u16
    then
      let v ← Slice.index_usize values j
      let i := alloc.vec.Vec.len v
      if i != len
      then
        let i1 ← lift (UScalar.cast .U16 j)
        let first1 ← i1 + 1#u16
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [all_live::coordinator::misfit]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.misfit_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => coordinator.misfit_loop.body values len iter1
      first1)
    (iter, first)

/-- [all_live::coordinator::misfit]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.misfit
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result Std.U16
  := do
  let i := Slice.len values
  coordinator.misfit_loop { start := 0#usize, «end» := i } values len 0#u16

/-- [all_live::coordinator::require]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.require
  (failed : Std.U16) : Result (core.result.Result Unit Abort) := do
  if failed = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party failed))

/-- [all_live::coordinator::keep]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.keep_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (all : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← Slice.index_usize all k
    let i2 ← lift (i1 &&& i)
    let s ← Slice.update all k i2
    ok (cont (iter1, s))

/-- [all_live::coordinator::keep]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.keep_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (all : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, all1) => coordinator.keep_loop.body bits iter1 all1)
    (iter, all)

/-- [all_live::coordinator::keep]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.keep
  (bits : Slice Std.U8) (all : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len all
  coordinator.keep_loop { start := 0#usize, «end» := i } bits all

/-- [all_live::coordinator::common]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.common_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8)
  (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U16) ((alloc.vec.Vec Std.U8) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, first))
  | some j =>
    let v ← Slice.index_usize values j
    let s := alloc.vec.Vec.deref v
    let o1 ← pack.take_bits s count
    match o1 with
    | none =>
      if first = 0#u16
      then
        let i ← lift (UScalar.cast .U16 j)
        let first1 ← i + 1#u16
        ok (cont (iter1, all, first1))
      else ok (cont (iter1, all, first))
    | some bits =>
      let s1 := alloc.vec.Vec.deref bits
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
      let s3 ← coordinator.keep s1 s2
      let all1 := deref_mut_back s3
      ok (cont (iter1, all1, first))

/-- [all_live::coordinator::common]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.common_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U8) (first : Std.U16) :
  Result ((alloc.vec.Vec Std.U8) × Std.U16)
  := do
  loop
    (fun (iter1, all1, first1) => coordinator.common_loop.body values count
      iter1 all1 first1)
    (iter, all, first)

/-- [all_live::coordinator::common]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.common
  (values : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U16)
  := do
  let all ← alloc.vec.from_elem core.clone.CloneU8 1#u8 count
  let i := Slice.len values
  coordinator.common_loop { start := 0#usize, «end» := i } values count all
    0#u16

/-- [all_live::coordinator::add_mod_q]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.add_mod_q_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize z l
    let a1 ← Slice.index_usize x l
    let a2 ← mldsa.ring.add_assign a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [all_live::coordinator::add_mod_q]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.add_mod_q_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => coordinator.add_mod_q_loop.body x iter1 z1)
    (iter, z)

/-- [all_live::coordinator::add_mod_q]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.add_mod_q
  (x : Slice (Array Std.U32 256#usize)) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  coordinator.add_mod_q_loop { start := 0#usize, «end» := i } x z

/-- [all_live::coordinator::add_responses]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.add_responses_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Std.U16) (Std.U16 × (Slice (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, z))
  | some j =>
    let v ← Slice.index_usize values j
    let i ← params.RESPONSE
    let i1 ← i * m
    let i2 ← m + 1#usize
    let i3 ← params.RESPONSE
    let i4 ← i3 * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i4 }
    let i5 := Slice.len z
    let part ← pack.take s 23#u32 i5
    let s1 := alloc.vec.Vec.deref part
    let b ← pack.below_q s1
    if b
    then
      let s2 := alloc.vec.Vec.deref part
      let z1 ← coordinator.add_mod_q s2 z
      ok (cont (iter1, z1, first))
    else
      if first = 0#u16
      then
        let i6 ← lift (UScalar.cast .U16 j)
        let first1 ← i6 + 1#u16
        ok (cont (iter1, z, first1))
      else ok (cont (iter1, z, first))

/-- [all_live::coordinator::add_responses]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.add_responses_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) (first : Std.U16) :
  Result (Std.U16 × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1, first1) => coordinator.add_responses_loop.body values m
      iter1 z1 first1)
    (iter, z, first)

/-- [all_live::coordinator::add_responses]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.add_responses
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Std.U16 × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len values
  coordinator.add_responses_loop { start := 0#usize, «end» := i } values m z
    0#u16

/-- [all_live::coordinator::{all_live::coordinator::Session}::committed]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.Session.committed_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (i : Std.U32) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (digests : alloc.vec.Vec Std.U8)
  (total : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U32 256#usize))) ((alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digests, total))
  | some j =>
    let v ← Slice.index_usize values j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let digests1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
    let v1 ← Slice.index_usize values j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := 64#usize }
    let i2 ← params.K * i1
    let v2 ← pack.take s1 i i2
    let s2 := alloc.vec.Vec.deref v2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut total)
    let s4 ← padded.add s2 i s3
    let total1 := deref_mut_back s4
    ok (cont (iter1, digests1, total1))

/-- [all_live::coordinator::{all_live::coordinator::Session}::committed]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.Session.committed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (i : Std.U32) (i1 : Std.Usize)
  (digests : alloc.vec.Vec Std.U8)
  (total : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, digests1, total1) => coordinator.Session.committed_loop.body
      values i i1 iter1 digests1 total1)
    (iter, digests, total)

/-- [all_live::coordinator::{all_live::coordinator::Session}::committed]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.committed
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result coordinator.Session Abort)
  := do
  let i := Slice.len values
  let i1 ← params.Row.parties g.row
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i2 ← params.Row.padded_len g.row
    let len ← g.row.attempts * i2
    let i3 ← 64#usize + len
    let i4 ← coordinator.misfit values i3
    let r ← coordinator.require i4
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a := Array.repeat 256#usize 0#u32
      let i5 ← params.K * g.row.attempts
      let total ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU32) a i5
      let i6 := Slice.len values
      let (digests, total1) ←
        coordinator.Session.committed_loop { start := 0#usize, «end» := i6 }
          values g.row.bits g.row.attempts (alloc.vec.Vec.new Std.U8) total
      let sum ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
      let s := alloc.vec.Vec.deref total1
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let s2 ← pack.put s g.row.bits s1 0#usize
      let sum1 := deref_mut_back s2
      let a1 := Array.repeat 64#usize 0#u8
      ok (core.result.Result.Ok
        {
          gid := g.gid,
          stage := 1#u8,
          digests,
          sum := sum1,
          mu := a1,
          seeds := (alloc.vec.Vec.new Std.U8),
          picks := (alloc.vec.Vec.new steer.Pick),
          passed := 0#u64
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Session (core.convert.FromSame Abort) residual

/-- [all_live::coordinator::{all_live::coordinator::Session}::passed]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.impl.passed
  (self : coordinator.Session) : Result Std.U64 := do
  ok self.passed

/-- [all_live::coordinator::{all_live::coordinator::Session}::ready]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.ready
  (self : coordinator.Session) (g : group.Group) (stage : Std.U8)
  (values : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  if self.stage = stage
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.gid ()
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g.gid ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    if b
    then
      let i ← params.Row.parties g.row
      if values = i
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [all_live::coordinator::{all_live::coordinator::Session}::reveal]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.reveal
  (self : coordinator.Session) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    coordinator.Session)
  := do
  let i ← params.Row.parties g.row
  let r ← coordinator.Session.ready self g 1#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← group.Group.mu g ctx msg
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.digests
      let s := alloc.vec.Vec.deref self.sum
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (core.result.Result.Ok out1, { self with stage := 2#u8, mu := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [all_live::coordinator::{all_live::coordinator::Session}::revealed]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.Session.revealed_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some j =>
    let v ← Slice.index_usize values j
    let s := alloc.vec.Vec.deref v
    let seeds1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 seeds s
    ok (cont (iter1, seeds1))

/-- [all_live::coordinator::{all_live::coordinator::Session}::revealed]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.Session.revealed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (seeds : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, seeds1) => coordinator.Session.revealed_loop.body values iter1
      seeds1)
    (iter, seeds)

/-- [all_live::coordinator::{all_live::coordinator::Session}::revealed]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.revealed
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready self g 2#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← coordinator.misfit values 48#usize
    let r1 ← coordinator.require i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 := Slice.len values
      let seeds ←
        coordinator.Session.revealed_loop { start := 0#usize, «end» := i2 }
          values (alloc.vec.Vec.new Std.U8)
      let s := alloc.vec.Vec.deref self.digests
      let s1 := alloc.vec.Vec.deref seeds
      let i3 ← padded.unopened g s s1
      let r2 ← coordinator.require i3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 seeds
        ok (core.result.Result.Ok seeds,
          { self with stage := 3#u8, seeds := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [all_live::coordinator::{all_live::coordinator::Session}::flagged]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.Session.flagged_loop.body
  (p : params.Pieces) (i : Std.U16) (i1 : Std.U16) (a : Array Std.I32 5#usize)
  (i2 : Std.I32) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64)
  (i7 : Std.Usize) (i8 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v2 : alloc.vec.Vec Std.U8) (t : steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (all : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Session ×
    (alloc.vec.Vec Std.U8)) (coordinator.Session × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, request))
  | some k =>
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) all k
    let i10 ← lift (core.convert.num.FromU64U8.from i9)
    let i11 ← self.passed + i10
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) all k
    if i12 = 1#u8
    then
      let i13 := alloc.vec.Vec.len self.picks
      if i13 < params.ANSWERS
      then
        let s2 := alloc.vec.Vec.deref self.sum
        let s3 := alloc.vec.Vec.deref self.seeds
        let w ←
          padded.open
            {
              row :=
                {
                  kind := p,
                  t := i,
                  n := i1,
                  weights := a,
                  dense := i2,
                  variance := i3,
                  bound := i4,
                  bits := i5,
                  hidden := i6,
                  attempts := i7,
                  cells := i8,
                  table := v
                },
              gid := a1,
              pk := v1,
              key := pk,
              digests := v2,
              steer := t,
              nonce := s,
              pad := s1
            } s2 s3 k 1#usize
        let s4 := alloc.vec.Vec.deref w
        let o1 ← steer.steer t i6 self.mu s4
        match o1 with
        | none => ok (cont (iter1, { self with passed := i11 }, request))
        | some p1 =>
          let v3 ← alloc.vec.Vec.push self.picks p1
          let i14 ← lift (UScalar.cast .U16 k)
          let a2 ← lift (core.num.U16.to_le_bytes i14)
          let s5 ← lift (Array.to_slice a2)
          let request1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s5
          ok (cont (iter1, { self with picks := v3, passed := i11 }, request1))
      else ok (cont (iter1, { self with passed := i11 }, request))
    else ok (cont (iter1, { self with passed := i11 }, request))

/-- [all_live::coordinator::{all_live::coordinator::Session}::flagged]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.Session.flagged_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (p : params.Pieces) (i : Std.U16) (i1 : Std.U16) (a : Array Std.I32 5#usize)
  (i2 : Std.I32) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64)
  (i7 : Std.Usize) (i8 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v2 : alloc.vec.Vec Std.U8) (t : steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (all : alloc.vec.Vec Std.U8)
  (request : alloc.vec.Vec Std.U8) :
  Result (coordinator.Session × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, request1) => coordinator.Session.flagged_loop.body p i
      i1 a i2 i3 i4 i5 i6 i7 i8 v a1 v1 pk v2 t s s1 all iter1 self1 request1)
    (iter, self, request)

/-- [all_live::coordinator::{all_live::coordinator::Session}::flagged]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.flagged
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready self g 3#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (all, false_bits) ← coordinator.common values g.row.attempts
    let r1 ← coordinator.require false_bits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len all
      let (self1, request) ←
        coordinator.Session.flagged_loop { start := 0#usize, «end» := i1 } self
          g.row.kind g.row.t g.row.n g.row.weights g.row.dense g.row.variance
          g.row.bound g.row.bits g.row.hidden g.row.attempts g.row.cells
          g.row.table g.gid g.pk g.key g.digests g.steer g.nonce g.pad all
          (alloc.vec.Vec.new Std.U8)
      let b ← alloc.vec.Vec.is_empty Global request
      if b
      then ok (core.result.Result.Ok none, { self1 with stage := 4#u8 })
      else
        ok (core.result.Result.Ok (some request), { self1 with stage := 4#u8 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [all_live::coordinator::{all_live::coordinator::Session}::responded]: loop body 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.all_live.coordinator.Session.responded_loop.body
  (v : alloc.vec.Vec steer.Pick) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (found : Option (alloc.vec.Vec Std.U8)) (wide : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.vec.Vec Std.U8)) × Std.U16) ((Option (alloc.vec.Vec Std.U8)) ×
    Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, wide))
  | some m =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice steer.Pick) v
        m
    let z ← steer.offset p.offset
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (first, s1) ← coordinator.add_responses values m s
    let (z1, wide1) ←
      if wide = 0#u16
      then let z2 := deref_mut_back s1
           ok (z2, first)
      else let z2 := deref_mut_back s1
           ok (z2, wide)
    let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
    let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let b := core.option.Option.is_none found
    if b
    then
      let s2 ← lift (Array.to_slice p.hash)
      let s3 := alloc.vec.Vec.deref z1
      let s4 := alloc.vec.Vec.deref p.w1
      let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sig)
      let (b1, s6) ← mldsa.verify.PublicKey.assemble_for g.key p.c s2 s3 s4 s5
      if b1
      then let sig1 := deref_mut_back1 s6
           ok (cont (iter1, some sig1, wide1))
      else ok (cont (iter1, found, wide1))
    else ok (cont (iter1, found, wide1))

/-- [all_live::coordinator::{all_live::coordinator::Session}::responded]: loop 0:
    Source: 'all-live/src/coordinator.rs' -/
@[rust_loop]
def _root_.all_live.coordinator.Session.responded_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec steer.Pick)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (found : Option (alloc.vec.Vec Std.U8)) (wide : Std.U16) :
  Result ((Option (alloc.vec.Vec Std.U8)) × Std.U16)
  := do
  loop
    (fun (iter1, found1, wide1) => coordinator.Session.responded_loop.body v g
      values iter1 found1 wide1)
    (iter, found, wide)

/-- [all_live::coordinator::{all_live::coordinator::Session}::responded]:
    Source: 'all-live/src/coordinator.rs' -/
def _root_.all_live.coordinator.Session.responded
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready self g 4#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := alloc.vec.Vec.len self.picks
    let i2 ← params.RESPONSE
    let i3 ← i2 * i1
    let i4 ← coordinator.misfit values i3
    let r1 ← coordinator.require i4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i5 := alloc.vec.Vec.len self.picks
      let (found, wide) ←
        coordinator.Session.responded_loop { start := 0#usize, «end» := i5 }
          self.picks g values none 0#u16
      let r2 ← coordinator.require wide
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok found, { self with stage := 5#u8 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

end all_live
