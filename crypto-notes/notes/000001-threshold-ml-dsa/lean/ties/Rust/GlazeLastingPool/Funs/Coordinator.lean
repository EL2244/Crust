-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingPool.Types
import Rust.GlazeLastingPool.Funs.GlazeProofSrcPack
import Rust.GlazeLastingPool.Funs.Pool
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::coordinator::complete]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.complete
  (gather : Option moulin_mpc.gather.Gather) : Result Bool := do
  match gather with
  | none => ok false
  | some g =>
    let v ← moulin_mpc.gather.Gather.owing g
    alloc.vec.Vec.is_empty Global v

/-- [glaze_lasting::coordinator::replies]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.replies_loop.body
  (common : Slice Std.U8) («private» : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place =>
    let reply ← alloc.slice.Slice.to_vec core.clone.CloneU8 common
    let v ← Slice.index_usize «private» place
    let s := alloc.vec.Vec.deref v
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
    let out1 ← alloc.vec.Vec.push out reply1
    ok (cont (iter1, out1))

/-- [glaze_lasting::coordinator::replies]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.replies_loop
  (iter : core.ops.range.Range Std.Usize) (common : Slice Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.replies_loop.body common «private» iter1
      out1)
    (iter, out)

/-- [glaze_lasting::coordinator::replies]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.replies
  (common : Slice Std.U8) («private» : Slice (alloc.vec.Vec Std.U8))
  (size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) size
  coordinator.replies_loop { start := 0#usize, «end» := size } common «private»
    out

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::new]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Pool.new
  (request : pool.Request) :
  Result (coordinator.Pool × (alloc.vec.Vec Std.U8))
  := do
  let task ← pool.Request.task request
  let bytes ← moulin_mpc.task.Task.write task
  let channel ← moulin_mpc.channel.Channel.coordinator task 0#usize none
  let v ← pool.Request.fields request 0#usize
  let p ← moulin_mpc.parties.Parties.Insts.CoreCloneClone.clone channel.parties
  let g ← moulin_mpc.gather.Gather.new v p
  let r ← pool.Request.Insts.CoreCloneClone.clone request
  ok
    ({
       request := r,
       channel,
       gather := (some g),
       round := 0#usize,
       last := (alloc.vec.Vec.new glaze_proof.field.Fp)
     }, bytes)

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::take]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Pool.take
  (self : coordinator.Pool) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × coordinator.Pool)
  := do
  match self.gather with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some gather =>
    let (r, gather1) ← moulin_mpc.gather.Gather.take gather place message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), { self with gather := (some gather1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit error.Abort.Insts.CoreConvertFromAbort residual
      ok (r1, { self with gather := (some gather1) })

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::close]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.Pool.close_loop.body
  (values : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values k
    let f1 ← pool.moved f
    let v1 ← alloc.vec.Vec.push v f1
    ok (cont (iter1, v1))

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::close]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.Pool.close_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => coordinator.Pool.close_loop.body values iter1 v1)
    (iter, v)

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::close]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Pool.close
  (self : coordinator.Pool) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × coordinator.Pool)
  := do
  let b ← coordinator.complete self.gather
  let r ← error.check error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.gather
    let r1 ← core.option.Option.ok_or o error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let size := alloc.vec.Vec.len self.request.set
      let handed ←
        if self.round = pool.MULTIPLY
        then
          do
          let s ← moulin_mpc.gather.Gather.products val
          session.hand_out self.request.plan size s
        else ok (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp))
      let (landed, «private») ← moulin_mpc.gather.Gather.close val handed
      let c ← moulin_mpc.channel.Channel.absorb self.channel landed
      let i ← self.round + 1#usize
      let i1 ← pool.Request.rounds self.request
      if i < i1
      then
        let v ← pool.Request.fields self.request i
        let p ← moulin_mpc.parties.Parties.Insts.CoreCloneClone.clone c.parties
        let g ← moulin_mpc.gather.Gather.new v p
        let s ← moulin_mpc.channel.Landed.all_common landed
        let s1 := alloc.vec.Vec.deref «private»
        let v1 ← coordinator.replies s s1 size
        ok (core.result.Result.Ok v1,
          { self with channel := c, gather := (some g), round := i })
      else
        let values ←
          moulin_mpc.channel.Landed.values
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
        let i2 := alloc.vec.Vec.len values
        let v ←
          coordinator.Pool.close_loop { start := 0#usize, «end» := i2 }
            self.last values
        let s ← moulin_mpc.channel.Landed.all_common landed
        let s1 := alloc.vec.Vec.deref «private»
        let v1 ← coordinator.replies s s1 size
        ok (core.result.Result.Ok v1,
          { self with channel := c, gather := o1, round := i, last := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with gather := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::public]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Pool.public
  (self : coordinator.Pool) : Result glaze_joined.pool.Public := do
  let set ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.request.set
  let a := Array.repeat 64#usize 0#u8
  ok
    {
      sid := self.channel.sid,
      last := a,
      set,
      blocks := self.request.layout.blocks
    }

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Pool}::ready]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Pool.ready (self : coordinator.Pool) : Result Bool := do
  ok (core.option.Option.is_none self.gather)

/-- [glaze_lasting::coordinator::commit_request]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.commit_request
  (pool1 : glaze_joined.pool.Public) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  glaze_joined.coordinator.commit_request pool1 block

/-- [glaze_lasting::coordinator::score_of]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.score_of
  (pick : Option glaze_joined.steer.Pick) : Result (Option Std.U64) := do
  match pick with
  | none => ok none
  | some p => ok (some p.score)

/-- [glaze_lasting::coordinator::add_values]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.add_values_loop.body
  (values : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (f, index_mut_back) ← Slice.index_mut_usize sums i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) values i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let s := index_mut_back f2
    ok (cont (iter1, s))

/-- [glaze_lasting::coordinator::add_values]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.add_values_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_proof.field.Fp)
  (values : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_values_loop.body values iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::coordinator::add_values]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.add_values
  (sums : Slice glaze_proof.field.Fp) (bytes : Slice Std.U8) :
  Result (Bool × (Slice glaze_proof.field.Fp))
  := do
  let i := Slice.len sums
  let o ← glaze_joined.wire.get_fps bytes i
  match o with
  | none => ok (false, sums)
  | some values =>
    let i1 := Slice.len sums
    let sums1 ←
      coordinator.add_values_loop { start := 0#usize, «end» := i1 } sums values
    ok (true, sums1)

/-- [glaze_lasting::coordinator::totals]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.totals_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let v ← Slice.index_usize replies l
    let s1 := alloc.vec.Vec.deref v
    let (_, s2) ← coordinator.add_values s s1
    let sums1 := deref_mut_back s2
    ok (cont (iter1, sums1))

/-- [glaze_lasting::coordinator::totals]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.totals_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, sums1) => coordinator.totals_loop.body replies iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::coordinator::totals]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.totals
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let sums ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO count
  let i := Slice.len replies
  coordinator.totals_loop { start := 0#usize, «end» := i } replies sums

/-- [glaze_lasting::coordinator::in_window]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.in_window_loop.body
  (g : glaze_joined.keys.Group) (picks : Slice (Option Std.U64))
  (sums : Slice glaze_proof.field.Fp) (last : Slice glaze_proof.field.Fp)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ← Slice.index_usize picks k
    let b := core.option.Option.is_some o1
    if b
    then
      let i ← first + k
      let i1 := Slice.len last
      if i < i1
      then
        let f ← Slice.index_usize sums k
        let i2 ← first + k
        let f1 ← Slice.index_usize last i2
        let s ← lift (Array.to_slice (Array.make 2#usize [ f, f1 ]))
        let b1 ← glaze_joined.wire.in_window g s
        if b1
        then let out1 ← alloc.vec.Vec.push out k
             ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [glaze_lasting::coordinator::in_window]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.in_window_loop
  (iter : core.ops.range.Range Std.Usize) (g : glaze_joined.keys.Group)
  (picks : Slice (Option Std.U64)) (sums : Slice glaze_proof.field.Fp)
  (last : Slice glaze_proof.field.Fp) (first : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.in_window_loop.body g picks sums last
      first iter1 out1)
    (iter, out)

/-- [glaze_lasting::coordinator::in_window]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.in_window
  (g : glaze_joined.keys.Group) (picks : Slice (Option Std.U64))
  (sums : Slice glaze_proof.field.Fp) (last : Slice glaze_proof.field.Fp)
  (first : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len sums
  coordinator.in_window_loop { start := 0#usize, «end» := i } g picks sums last
    first (alloc.vec.Vec.new Std.Usize)

/-- [glaze_lasting::coordinator::first_least]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.first_least_loop.body
  (picks : Slice (Option Std.U64)) (passing : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (best : Option Std.Usize)
  (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize) ×
    Std.U64) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some i =>
    let i1 ← Slice.index_usize passing i
    let o1 ← Slice.index_usize picks i1
    match o1 with
    | none => ok (cont (iter1, best, least))
    | some score =>
      let b := core.option.Option.is_none best
      if b
      then
        let i2 ← Slice.index_usize passing i
        ok (cont (iter1, some i2, score))
      else
        if score < least
        then
          let i2 ← Slice.index_usize passing i
          ok (cont (iter1, some i2, score))
        else ok (cont (iter1, best, least))

/-- [glaze_lasting::coordinator::first_least]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.first_least_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option Std.U64))
  (passing : Slice Std.Usize) (best : Option Std.Usize) (least : Std.U64) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, best1, least1) => coordinator.first_least_loop.body picks
      passing iter1 best1 least1)
    (iter, best, least)

/-- [glaze_lasting::coordinator::first_least]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.first_least
  (picks : Slice (Option Std.U64)) (passing : Slice Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len passing
  coordinator.first_least_loop { start := 0#usize, «end» := i } picks passing
    none core.num.U64.MAX

/-- [glaze_lasting::coordinator::sized]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.sized_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (least : Std.Usize) (exact : Bool)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some l =>
    let v ← Slice.index_usize replies l
    let len := alloc.vec.Vec.len v
    ok (cont (iter1, ok1 && ((len >= least) && ((¬ exact) || (len = least)))))

/-- [glaze_lasting::coordinator::sized]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (least : Std.Usize) (exact : Bool)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.sized_loop.body replies least exact iter1
      ok2)
    (iter, ok1)

/-- [glaze_lasting::coordinator::sized]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.sized
  (replies : Slice (alloc.vec.Vec Std.U8)) (least : Std.Usize) (exact : Bool) :
  Result Bool
  := do
  let i := Slice.len replies
  coordinator.sized_loop { start := 0#usize, «end» := i } replies least exact
    true

/-- [glaze_lasting::coordinator::add_parts]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.add_parts_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  («to» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize replies l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «from», «end» := «to» }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_lasting::coordinator::add_parts]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.add_parts_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_parts_loop.body replies «from» «to»
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::coordinator::add_parts]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.add_parts
  (out : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.add_parts_loop { start := 0#usize, «end» := i } out replies
    «from» «to»

/-- [glaze_lasting::coordinator::front]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.front (tossed : Bool) : Result Std.Usize := do
  if tossed
  then glaze_joined.wire.LINK + strings.SHORT
  else ok glaze_joined.wire.LINK

/-- [glaze_lasting::coordinator::tails]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.tails_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize replies l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «from» }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::coordinator::tails]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.tails_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.tails_loop.body replies «from» iter1
      out1)
    (iter, out)

/-- [glaze_lasting::coordinator::tails]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.tails
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len replies
  coordinator.tails_loop { start := 0#usize, «end» := i1 } replies «from» out

/-- [glaze_lasting::coordinator::summed]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.summed_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec glaze_proof.field.Fp) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × Bool) ((alloc.vec.Vec glaze_proof.field.Fp) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, ok1))
  | some l =>
    let v ← Slice.index_usize replies l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := glaze_joined.wire.LINK }
    let o1 ← glaze_joined.wire.get_fps s 4#usize
    let b := core.option.Option.is_some o1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let v1 ← Slice.index_usize replies l
    let i ← glaze_proof.pack.fp_bytes count
    let i1 ← «at» + i
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := «at», «end» := i1 }
    let (b1, s3) ← coordinator.add_values s1 s2
    let sums1 := deref_mut_back s3
    ok (cont (iter1, sums1, (ok1 && b) && b1))

/-- [glaze_lasting::coordinator::summed]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.summed_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (sums : alloc.vec.Vec glaze_proof.field.Fp) (ok1 : Bool)
  :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × Bool)
  := do
  loop
    (fun (iter1, sums1, ok2) => coordinator.summed_loop.body replies «at» count
      iter1 sums1 ok2)
    (iter, sums, ok1)

/-- [glaze_lasting::coordinator::summed]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.summed
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (Option (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let sums ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO count
  let i := Slice.len replies
  let (sums1, ok1) ←
    coordinator.summed_loop { start := 0#usize, «end» := i } replies «at» count
      sums true
  if ok1
  then ok (some sums1)
  else ok none

/-- [glaze_lasting::coordinator::add_checks]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.add_checks_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != place
    then
      let i ← lift (UScalar.cast_fromBool .Usize (place > l))
      let i1 ← place - i
      let «at» ← each * i1
      let v ← Slice.index_usize replies l
      let i2 ← «at» + each
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := «at», «end» := i2 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting::coordinator::add_checks]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.add_checks_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (each : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_checks_loop.body replies place each
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::coordinator::add_checks]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.add_checks
  (out : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (place : Std.Usize) (each : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.add_checks_loop { start := 0#usize, «end» := i } out replies
    place each

/-- [glaze_lasting::coordinator::add_proof]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.add_proof
  (out : alloc.vec.Vec Std.U8) (proof : Slice Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len proof
  let i1 ← lift (UScalar.cast .Usize core.num.U16.MAX)
  if i > i1
  then ok (false, out)
  else
    let i2 := Slice.len proof
    let i3 ← lift (UScalar.cast .U16 i2)
    let a ← lift (core.num.U16.to_le_bytes i3)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 proof
    ok (true, out2)

/-- [glaze_lasting::coordinator::add_proofs]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.add_proofs_loop.body
  (proofs : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) (Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, out))
  | some i =>
    let i1 ← Slice.index_usize places i
    let v ← Slice.index_usize proofs i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «from» }
    let (b, out1) ← coordinator.add_proof out s
    ok (cont (iter1, out1, ok1 && b))

/-- [glaze_lasting::coordinator::add_proofs]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.add_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (proofs : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (places : Slice Std.Usize) (ok1 : Bool) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, ok2) => coordinator.add_proofs_loop.body proofs «from»
      places iter1 out1 ok2)
    (iter, out, ok1)

/-- [glaze_lasting::coordinator::add_proofs]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.add_proofs
  (out : alloc.vec.Vec Std.U8) (proofs : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) (places : Slice Std.Usize) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len places
  coordinator.add_proofs_loop { start := 0#usize, «end» := i } out proofs
    «from» places true

/-- [glaze_lasting::coordinator::requests]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.requests_loop.body
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (each : Std.Usize) (proofs : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) (threshold : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1))
  | some place =>
    let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
    let request1 ← coordinator.add_checks request replies place each
    let v ← strings.verified place t threshold
    let s := alloc.vec.Vec.deref v
    let (b, request2) ← coordinator.add_proofs request1 proofs «from» s
    let out1 ← alloc.vec.Vec.push out request2
    ok (cont (iter1, out1, ok1 && b))

/-- [glaze_lasting::coordinator::requests]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.requests_loop
  (iter : core.ops.range.Range Std.Usize) (head : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (proofs : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (threshold : Std.Usize) (t : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, ok2) => coordinator.requests_loop.body head replies each
      proofs «from» threshold t iter1 out1 ok2)
    (iter, out, ok1)

/-- [glaze_lasting::coordinator::requests]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.requests
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (each : Std.Usize) (proofs : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) (threshold : Std.Usize) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let t := Slice.len replies
  let i := Slice.len replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let (out1, ok1) ←
    coordinator.requests_loop { start := 0#usize, «end» := t } head replies
      each proofs «from» threshold t out true
  if ok1
  then ok (some out1)
  else ok none

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::new]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.new
  (group : glaze_joined.keys.Group) (pool1 : glaze_joined.pool.Public)
  (block : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option coordinator.Block)
  := do
  let o ← glaze_joined.coordinator.Block.new group pool1 block replies
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue b =>
    let head ← glaze_joined.wire.head pool1.sid block
    let i := alloc.vec.Vec.len pool1.set
    ok (some
      {
        inner := b,
        group,
        head,
        block,
        size := i,
        picks := (alloc.vec.Vec.new (Option Std.U64)),
        sums := (alloc.vec.Vec.new glaze_proof.field.Fp),
        proofs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      coordinator.Block residual

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::reveal_request]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.reveal_request
  (self : coordinator.Block) : Result (alloc.vec.Vec Std.U8) := do
  glaze_joined.coordinator.Block.reveal_request self.inner

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::take_seeds]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.take_seeds
  (self : coordinator.Block) (message : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Bool × coordinator.Block)
  := do
  let (b, b1) ←
    glaze_joined.coordinator.Block.take_seeds self.inner message replies
  ok (b, { self with inner := b1 })

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::steer]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.steer
  (self : coordinator.Block) (k : Std.Usize) :
  Result (Option glaze_joined.steer.Pick)
  := do
  glaze_joined.coordinator.Block.steer self.inner k

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::score_request]: loop body 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.coordinator.Block.score_request_loop.body
  (picks : alloc.vec.Vec (Option glaze_joined.steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec (Option Std.U64))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.U64))) (alloc.vec.Vec (Option Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        glaze_joined.steer.Pick)) picks k
    let o2 ← coordinator.score_of o1
    let v1 ← alloc.vec.Vec.push v o2
    ok (cont (iter1, v1))

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::score_request]: loop 0:
    Source: 'glaze/lasting/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting.coordinator.Block.score_request_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec (Option Std.U64))
  (picks : alloc.vec.Vec (Option glaze_joined.steer.Pick)) :
  Result (alloc.vec.Vec (Option Std.U64))
  := do
  loop
    (fun (iter1, v1) => coordinator.Block.score_request_loop.body picks iter1
      v1)
    (iter, v)

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::score_request]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.score_request
  (self : coordinator.Block)
  (picks : alloc.vec.Vec (Option glaze_joined.steer.Pick)) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Block)
  := do
  let i := alloc.vec.Vec.len picks
  let v := alloc.vec.Vec.with_capacity (Option Std.U64) i
  let i1 := alloc.vec.Vec.len picks
  let v1 ←
    coordinator.Block.score_request_loop { start := 0#usize, «end» := i1 } v
      picks
  let (v2, b) ← glaze_joined.coordinator.Block.score_request self.inner picks
  ok (v2,
    {
      self
        with
        inner := b,
        picks := v1,
        sums := (alloc.vec.Vec.new glaze_proof.field.Fp)
    })

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::take_scores]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.take_scores
  (self : coordinator.Block) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Bool × coordinator.Block)
  := do
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
  let (b, b1) ← glaze_joined.coordinator.Block.take_scores self.inner replies
  if b
  then
    let v ← coordinator.totals replies gp.row.core.per_block
    ok (true, { self with inner := b1, sums := v })
  else ok (false, { self with inner := b1 })

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::passing]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.passing
  (self : coordinator.Block) (pool1 : coordinator.Pool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  if self.block >= pool1.request.layout.blocks
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    let s := alloc.vec.Vec.deref self.picks
    let s1 := alloc.vec.Vec.deref self.sums
    let s2 := alloc.vec.Vec.deref pool1.last
    let gp ←
      glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref
        self.group
    let i ← self.block * gp.row.core.per_block
    coordinator.in_window self.group s s1 s2 i

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::call]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.call
  (self : coordinator.Block) (pool1 : coordinator.Pool) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.picks
  let v ← coordinator.Block.passing self pool1
  let s1 := alloc.vec.Vec.deref v
  coordinator.first_least s s1

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::prove_request]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.prove_request
  (self : coordinator.Block) (k : Std.Usize) (group : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← glaze_joined.coordinator.Block.prove_request self.inner k
  let i ← lift (UScalar.cast .U16 group)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::weigh_request]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.weigh_request
  (self : coordinator.Block) (pool1 : coordinator.Pool)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Option (alloc.vec.Vec Std.U8)) × coordinator.Block)
  := do
  let count ← claims.Lanes.count pool1.request.layout
  let «at» ← coordinator.front pool1.request.tossed
  let i ← glaze_proof.pack.fp_bytes count
  let «end» ← «at» + i
  let i1 := Slice.len replies
  if i1 != self.size
  then ok (none, self)
  else
    let b ← coordinator.sized replies «end» pool1.request.tossed
    if b
    then
      let o ← coordinator.summed replies «at» count
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.head
        let out1 ←
          coordinator.add_parts out replies 0#usize glaze_joined.wire.LINK
        let out2 ←
          coordinator.add_parts out1 replies glaze_joined.wire.LINK «at»
        let s := alloc.vec.Vec.deref val
        let v ← glaze_joined.wire.put_fps s
        let s1 := alloc.vec.Vec.deref v
        let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
        let v1 ← coordinator.tails replies «end»
        ok (some out3, { self with proofs := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U8) residual
        ok (o1, self)
    else ok (none, self)

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::open_request]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.open_request
  (self : coordinator.Block) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  if i != self.size
  then ok none
  else
    let i1 ← glaze_joined.tossed.OPENING
    let b ← coordinator.sized replies i1 true
    if b
    then
      let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.head
      let i2 ← glaze_joined.tossed.OPENING
      let out1 ← coordinator.add_parts out replies 0#usize i2
      ok (some out1)
    else ok none

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::answer_requests]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.answer_requests
  (self : coordinator.Block) (pool1 : coordinator.Pool)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let each ← check.bytes pool1.request.plan.lanes
  let i ← self.size - 1#usize
  let «end» ← i * each
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
  let i1 := Slice.len replies
  if i1 != self.size
  then ok none
  else
    let i2 := alloc.vec.Vec.len self.proofs
    if i2 != self.size
    then ok none
    else
      let b ← coordinator.sized replies «end» (¬ pool1.request.tossed)
      if b
      then
        if pool1.request.tossed
        then
          let s := alloc.vec.Vec.deref self.head
          coordinator.requests s replies each replies «end» gp.row.core.t
        else
          let s := alloc.vec.Vec.deref self.head
          let s1 := alloc.vec.Vec.deref self.proofs
          coordinator.requests s replies each s1 0#usize gp.row.core.t
      else ok none

/-- [glaze_lasting::coordinator::{glaze_lasting::coordinator::Block<'a>}::combine]:
    Source: 'glaze/lasting/src/coordinator.rs' -/
def _root_.glaze_lasting.coordinator.Block.combine
  (self : coordinator.Block) (k : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  glaze_joined.coordinator.Block.combine self.inner k replies

end glaze_lasting
