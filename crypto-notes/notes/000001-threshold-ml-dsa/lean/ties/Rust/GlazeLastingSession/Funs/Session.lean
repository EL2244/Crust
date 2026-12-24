-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSession.Types
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::session::scaled]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.scaled_loop.body
  (a : zq.Zq) (x : Array zq.Zq 31#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (z, index_mut_back) ← Array.index_mut_usize out c
    let z1 ← Array.index_usize x c
    let z2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul a z1
    let z3 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z2
    let a1 := index_mut_back z3
    ok (cont (iter1, a1))

/-- [glaze_lasting::session::scaled]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (a : zq.Zq)
  (x : Array zq.Zq 31#usize) (out : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => session.scaled_loop.body a x iter1 out1)
    (iter, out)

/-- [glaze_lasting::session::scaled]:
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.scaled
  (a : zq.Zq) (x : Array zq.Zq 31#usize) (y : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  session.scaled_loop { start := 0#usize, «end» := params.COLUMNS } a x y

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::pads]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.pads (self : session.Plan) : Result Std.Usize := do
  let i ← 2#usize * self.lanes
  let i1 ← i * self.groups
  1#usize + i1

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::toward]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.toward
  (self : session.Session) (place : Std.Usize) (group : Std.Usize) :
  Result (Slice zq.Zq)
  := do
  let i ← session.Plan.pads self.plan
  let i1 ← i * place
  let i2 ← i1 + 1#usize
  let i3 ← 2#usize * self.plan.lanes
  let i4 ← i3 * group
  let «at» ← i2 + i4
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.pads
  let i5 ← 2#usize * self.plan.lanes
  let i6 ← «at» + i5
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v
    { start := «at», «end» := i6 }

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::first]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.first
  (self : session.Plan) (group : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize * self.lanes
  let i1 ← i * group
  params.MASKS + i1

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::held]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.held_loop.body
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (group : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v l
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← i * group
    let i2 ← i1 + l
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 i2
    let z2 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let v2 := index_mut_back z2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::held]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.held_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (group : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1) => session.Session.held_loop.body i s group iter1 out1)
    (iter, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::held]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.held
  (self : session.Session) (place : Std.Usize) (group : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let s ← session.Session.toward self place group
  let v ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone s
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  session.Session.held_loop { start := 0#usize, «end» := self.plan.lanes }
    self.plan.lanes self.masks group out

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::others]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.others_loop.body
  (p : pairs.Pairs) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place =>
    if place != p.place
    then let out1 ← alloc.vec.Vec.push out place
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::others]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.others_loop
  (iter : core.ops.range.Range Std.Usize) (p : pairs.Pairs)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => session.Session.others_loop.body p iter1 out1)
    (iter, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::others]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.others
  (self : session.Session) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← pairs.Pairs.len self.pairs
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 ← pairs.Pairs.len self.pairs
  session.Session.others_loop { start := 0#usize, «end» := i1 } self.pairs out

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::rows]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.rows (self : session.Plan) : Result Std.Usize := do
  let i ← session.Plan.first self self.groups
  core.num.Usize.div_ceil i params.WIDTH

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::cover]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.cover
  (self : session.Plan) (group : Std.Usize) (e : Std.Usize) :
  Result Std.Usize
  := do
  let i ← session.Plan.rows self
  let i1 ← i + 1#usize
  let i2 ← 2#usize * group
  let i3 ← i1 + i2
  i3 + e

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::admitted]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.admitted
  (self : session.Session) (loaded : store.Loaded) :
  Result (core.result.Result Unit error.Abort)
  := do
  let s := alloc.vec.Vec.deref self.pairs.set
  store.Loaded.admits loaded self.load s

/-- [glaze_lasting::session::READY]
    Source: 'glaze/lasting/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.session.READY : Std.U8 := 8#u8

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::ready]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.ready (self : session.Session) : Result Bool := do
  ok (self.stage = session.READY)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::partners]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.partners_loop.body
  (self : session.Session) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.pairs.set i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        out k
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::partners]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.partners_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => session.Session.partners_loop.body self iter1 out1)
    (iter, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::partners]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.partners
  (self : session.Session) : Result (alloc.vec.Vec Std.Usize) := do
  let out ← session.Session.others self
  let i := alloc.vec.Vec.len out
  session.Session.partners_loop { start := 0#usize, «end» := i } self out

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::tagged]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.tagged
  (self : session.Session) (place : Std.Usize) (step : Std.U8)
  (context : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice context)
  let o ← pairs.Pairs.handed self.pairs place step s bytes
  ok (core.option.Option.is_some o)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::read]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.read_loop0.body
  (self : session.Session) (step : Std.U8) (context : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (size : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tagged : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tagged)
  | some k =>
    if tagged
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          others k
      let i1 ← size * k
      let i2 ← k + 1#usize
      let i3 ← size * i2
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := i1, «end» := i3 }
      let tagged1 ← session.Session.tagged self i step context s
      ok (cont (iter1, tagged1))
    else ok (cont (iter1, false))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::read]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.read_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Session)
  (step : Std.U8) (context : Array Std.U8 64#usize) (bytes : Slice Std.U8)
  (size : Std.Usize) (others : alloc.vec.Vec Std.Usize) (tagged : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, tagged1) => session.Session.read_loop0.body self step context
      bytes size others iter1 tagged1)
    (iter, tagged)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::read]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.read_loop1.body
  (bytes : Slice Std.U8) (size : Std.Usize) (count : Std.Usize)
  (cut : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) × Bool) ((alloc.vec.Vec
    ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fits))
  | some k =>
    if fits
    then
      let i ← size * k
      let i1 ← size * k
      let i2 ← i1 + cut
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := i, «end» := i2 }
      let o1 ← zq.unpack s count
      match o1 with
      | none => ok (cont (iter1, out, false))
      | some values =>
        let i3 ← size * k
        let i4 ← i3 + cut
        let i5 ← k + 1#usize
        let i6 ← size * i5
        let i7 ← i6 - pairs.TAG
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i4, «end» := i7 }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let out1 ← alloc.vec.Vec.push out (values, v)
        ok (cont (iter1, out1, true))
    else ok (cont (iter1, out, false))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::read]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.read_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (size : Std.Usize) (count : Std.Usize) (cut : Std.Usize)
  (out : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (fits : Bool) :
  Result ((alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) ×
    Bool)
  := do
  loop
    (fun (iter1, out1, fits1) => session.Session.read_loop1.body bytes size
      count cut iter1 out1 fits1)
    (iter, out, fits)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::read]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.read
  (self : session.Session) (step : Std.U8) (context : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) (size : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec ((alloc.vec.Vec zq.Zq) ×
    (alloc.vec.Vec Std.U8))) error.Abort)
  := do
  let others ← session.Session.others self
  let cut ← zq.bytes count
  let i := Slice.len bytes
  let i1 := alloc.vec.Vec.len others
  let i2 ← size * i1
  let r ← error.check error.Abort.Form (i = i2)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i3 := alloc.vec.Vec.len others
    let tagged ←
      session.Session.read_loop0 { start := 0#usize, «end» := i3 } self step
        context bytes size others true
    let r1 ← error.check error.Abort.Tag tagged
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i4 := alloc.vec.Vec.len others
      let out :=
        alloc.vec.Vec.with_capacity ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec
          Std.U8)) i4
      let i5 := alloc.vec.Vec.len others
      let (out1, fits) ←
        session.Session.read_loop1 { start := 0#usize, «end» := i5 } bytes size
          count cut out true
      let r2 ← error.check error.Abort.Form fits
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::passed]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.passed
  (self : session.Session) (loaded : store.Loaded) (failed : Std.U64) :
  Result (core.result.Result Unit error.Abort)
  := do
  let admitted ← session.Session.admitted self loaded
  let (admitted1, b) ←
    match admitted with
    | core.result.Result.Ok _ => ok (core.result.Result.Ok (), true)
    | core.result.Result.Err a =>
      do
      let b1 : Bool ←
        match a with
        | error.Abort.Engine _ => ok false
        | error.Abort.Task => ok false
        | error.Abort.Form => ok false
        | error.Abort.State => ok false
        | error.Abort.Bytes => ok false
        | error.Abort.Tag => ok false
        | error.Abort.Opening => ok false
        | error.Abort.Marked => ok true
        | error.Abort.Unwritten => ok false
        | error.Abort.Column => ok false
        | error.Abort.Matrix => ok false
        | error.Abort.OwnProjection => ok false
        | error.Abort.Projection => ok false
        | error.Abort.Early => ok false
        | error.Abort.Square => ok false
        | error.Abort.LaneBound => ok false
        | error.Abort.LaneClass => ok false
        | error.Abort.Transfer => ok false
        | error.Abort.Tie => ok false
        | error.Abort.Proof => ok false
        | error.Abort.Nobody => ok false
        | error.Abort.Faulty => ok false
      ok (admitted, b1)
  if b
  then
    let r ← error.check error.Abort.Column (failed = 0#u64)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok admitted1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
  else ok admitted1

/-- [glaze_lasting::session::WIPE]
    Source: 'glaze/lasting/src/session.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.session.WIPE : Result Std.Usize := 1#usize <<< 16#i32

/-- [glaze_lasting::session::UPLOAD]
    Source: 'glaze/lasting/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.session.UPLOAD : Std.U8 := 1#u8

/-- [glaze_lasting::session::EARLY]
    Source: 'glaze/lasting/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.session.EARLY : Std.U8 := 5#u8

/-- [glaze_lasting::session::ENDED]
    Source: 'glaze/lasting/src/session.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.session.ENDED : Std.U8 := core.num.U8.MAX

/-- [glaze_lasting::session::{impl core::clone::Clone for glaze_lasting::session::Plan}::clone]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.Insts.CoreCloneClone.clone
  (self : session.Plan) : Result session.Plan := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneBool self.opened
  let i ← lift (core.clone.impls.CloneUsize.clone self.groups)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.lanes)
  ok { opened := v, groups := i, lanes := i1 }

/-- Trait implementation: [glaze_lasting::session::{impl core::clone::Clone for glaze_lasting::session::Plan}]
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.Plan.Insts.CoreCloneClone : core.clone.Clone session.Plan := {
  clone := session.Plan.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::fits]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.fits (self : session.Plan) : Result Bool := do
  let n := alloc.vec.Vec.len self.opened
  let sized : Bool ←
    if n > 0#usize
    then
      do
      let i ← n % params.DEGREE
      if i = 0#usize
      then ok (n <= params.MOST_SLOTS)
      else ok false
    else ok false
  if sized
  then
    if self.groups <= params.MOST_GROUPS
    then if self.lanes = 3#usize
         then ok true
         else ok (self.lanes = 5#usize)
    else ok false
  else ok false

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::hidden]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Plan.hidden_loop.body
  (v : alloc.vec.Vec Bool) (place : Std.Usize) (signers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some slot =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v slot
    if b
    then ok (cont (iter1, out))
    else
      let i ← slot % signers
      if i = place
      then let out1 ← alloc.vec.Vec.push out slot
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::hidden]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Plan.hidden_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (place : Std.Usize) (signers : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => session.Plan.hidden_loop.body v place signers iter1
      out1)
    (iter, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Plan}::hidden]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Plan.hidden
  (self : session.Plan) (place : Std.Usize) (signers : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.opened
  session.Plan.hidden_loop { start := 0#usize, «end» := i } self.opened place
    signers (alloc.vec.Vec.new Std.Usize)

/-- [glaze_lasting::session::{impl core::clone::Clone for glaze_lasting::session::Step}::clone]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Step.Insts.CoreCloneClone.clone
  (self : session.Step) : Result session.Step := do
  ok self

/-- Trait implementation: [glaze_lasting::session::{impl core::clone::Clone for glaze_lasting::session::Step}]
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.Step.Insts.CoreCloneClone : core.clone.Clone session.Step := {
  clone := session.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::session::{impl core::marker::Copy for glaze_lasting::session::Step}]
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.Step.Insts.CoreMarkerCopy : core.marker.Copy session.Step := {
  cloneInst := session.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting::session::{impl core::marker::StructuralPartialEq for glaze_lasting::session::Step}]
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq session.Step := {
}

/-- [glaze_lasting::session::{impl core::cmp::PartialEq<glaze_lasting::session::Step> for glaze_lasting::session::Step}::eq]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Step.Insts.CoreCmpPartialEqStep.eq
  (self : session.Step) (other : session.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_lasting::session::{impl core::cmp::PartialEq<glaze_lasting::session::Step> for glaze_lasting::session::Step}]
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq session.Step
  session.Step := {
  eq := session.Step.Insts.CoreCmpPartialEqStep.eq
}

/-- [glaze_lasting::session::{impl core::cmp::Eq for glaze_lasting::session::Step}::assert_fields_are_eq]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : session.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting::session::{impl core::cmp::Eq for glaze_lasting::session::Step}]
    Source: 'glaze/lasting/src/session.rs' -/
@[reducible]
def _root_.glaze_lasting.session.Step.Insts.CoreCmpEq : core.cmp.Eq session.Step := {
  partialEqInst := session.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := session.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting::session::samples]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.samples
  (plan : session.Plan) : Result moulin_core.pack.Vector := do
  let i := alloc.vec.Vec.len plan.opened
  let i1 ← params.SAMPLE_BITS
  moulin_core.pack.Vector.integers i i1

/-- [glaze_lasting::session::products]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.products
  (plan : session.Plan) (signers : Std.Usize) :
  Result moulin_core.pack.Vector
  := do
  let bits ← params.product_bits signers
  let i := alloc.vec.Vec.len plan.opened
  let i1 ← 1#u64 <<< bits
  ok { count := i, bits, modulus := i1 }

/-- [glaze_lasting::session::handed]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.handed (bytes : Std.Usize) : Result moulin_mpc.wire.Field := do
  let i ← bytes + pairs.TAG
  let v ← moulin_core.pack.Vector.bytes i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s

/-- [glaze_lasting::session::fields]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.fields_loop.body
  (plan : session.Plan) (signers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec Std.Usize)
  (hidden : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, hidden))
  | some place =>
    let v ← session.Plan.hidden plan place signers
    let i := alloc.vec.Vec.len v
    let held1 ← alloc.vec.Vec.push held i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        held1 place
    let hidden1 ← hidden + i1
    ok (cont (iter1, held1, hidden1))

/-- [glaze_lasting::session::fields]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.fields_loop
  (iter : core.ops.range.Range Std.Usize) (plan : session.Plan)
  (signers : Std.Usize) (held : alloc.vec.Vec Std.Usize) (hidden : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, held1, hidden1) => session.fields_loop.body plan signers iter1
      held1 hidden1)
    (iter, held, hidden)

/-- [glaze_lasting::session::fields]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.fields
  (step : session.Step) (plan : session.Plan) (signers : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  match step with
  | session.Step.Upload =>
    let v ← session.samples plan
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s
    let i ← session.Plan.rows plan
    let i1 ← params.COLUMNS * i
    let i2 ← params.GAPS
    let i3 ← i1 + i2
    let i4 ← zq.bytes i3
    let f1 ← session.handed i4
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
        moulin_mpc.wire.Field 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | session.Step.Project =>
    let v ← moulin_core.pack.Vector.integers params.MASKS params.Z_BITS
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | session.Step.Early =>
    let i ← params.OPENED
    let i1 ← zq.bytes i
    let i2 ← i1 + 64#usize
    let f ← session.handed i2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | session.Step.Multiply =>
    let held := alloc.vec.Vec.with_capacity Std.Usize signers
    let (held1, hidden) ←
      session.fields_loop { start := 0#usize, «end» := signers } plan signers
        held 0#usize
    let v ← session.products plan signers
    let i := alloc.vec.Vec.len plan.opened
    let i1 ← i - hidden
    let f ← moulin_mpc.wire.Field.products v i1 held1
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [glaze_lasting::session::hand_out]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.hand_out_loop.body
  (v : alloc.vec.Vec Bool) (signers : Std.Usize)
  (slots : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some slot =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v slot
    let i ← if b
            then ok 0#usize
            else do
                 let i1 ← slot % signers
                 1#usize + i1
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) out i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) slots slot
    let v2 ← alloc.vec.Vec.push v1 f
    let out1 := index_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting::session::hand_out]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.hand_out_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (signers : Std.Usize) (slots : alloc.vec.Vec moulin_core.field.Fp)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => session.hand_out_loop.body v signers slots iter1
      out1)
    (iter, out)

/-- [glaze_lasting::session::hand_out]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.hand_out
  (plan : session.Plan) (signers : Std.Usize) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len sums
  let i1 := alloc.vec.Vec.len plan.opened
  if i != i1
  then ok (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp))
  else
    let i2 ← params.product_bits signers
    let slots ← ring.decode sums i2
    let i3 ← signers + 1#usize
    let out ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec
        moulin_core.field.Fp.Insts.CoreCloneClone) (alloc.vec.Vec.new
        moulin_core.field.Fp) i3
    let i4 := alloc.vec.Vec.len slots
    session.hand_out_loop { start := 0#usize, «end» := i4 } plan.opened signers
      slots out

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::turn]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.turn
  (self : session.Session) (stage : Std.U8) :
  Result ((core.result.Result Unit error.Abort) × session.Session)
  := do
  let r ← error.check error.Abort.State (self.stage = stage)
  ok (r, { self with stage := session.ENDED })

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.commit_loop0_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some r =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v r
    let z ← zq.Zq.from_big i
    let values1 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes
        values z
    ok (cont (iter1, values1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (values : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, values1) => session.Session.commit_loop0_loop0.body s iter1
      values1)
    (iter, values)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]: loop body 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.commit_loop0_loop1.body
  (p : pairs.Pairs) (v : alloc.vec.Vec Bool) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : ext.Load) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i2 : Std.U8) (o : Option draws.Draws)
  (v1 : ring.Vectors) (v2 : alloc.vec.Vec zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v3 : alloc.vec.Vec zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v5 : alloc.vec.Vec columns.Fresh) (v6 : alloc.vec.Vec columns.Keys)
  (s8 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i3 : Std.U64)
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done values)
  | some group =>
    let s9 ←
      session.Session.held
        {
          pairs := p,
          plan := { opened := v, groups := i, lanes := i1 },
          store := a,
          load := l,
          sid := a1,
          tossed := a2,
          stage := i2,
          draws := o,
          vectors := v1,
          weights := v2,
          keyed := s,
          rest := s1,
          ct := v3,
          phase := s2,
          slots := s3,
          squares := s4,
          y := s5,
          z := v4,
          matrix := o1,
          early := o2,
          masks := s6,
          pads := s7,
          fresh := v5,
          keys := v6,
          verdict := s8,
          spent := i3
        } place group
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s9
    let s10 := alloc.vec.Vec.deref v7
    let values1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        zq.Zq.Insts.ZeroizeDefaultIsZeroes values s10
    ok (cont (iter1, values1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]: loop 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.commit_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (p : pairs.Pairs)
  (v : alloc.vec.Vec Bool) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : ext.Load) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i2 : Std.U8) (o : Option draws.Draws)
  (v1 : ring.Vectors) (v2 : alloc.vec.Vec zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v3 : alloc.vec.Vec zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v4 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v5 : alloc.vec.Vec columns.Fresh) (v6 : alloc.vec.Vec columns.Keys)
  (s8 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i3 : Std.U64)
  (place : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, values1) => session.Session.commit_loop0_loop1.body p v i i1 a
      l a1 a2 i2 o v1 v2 s s1 v3 s2 s3 s4 s5 v4 o1 o2 s6 s7 v5 v6 s8 i3 place
      iter1 values1)
    (iter, values)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.commit_loop0.body
  (p : pairs.Pairs) (p1 : session.Plan) (a : Array Std.U8 64#usize)
  (l : ext.Load) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (i : Std.U8) (o : Option draws.Draws) (v : ring.Vectors)
  (v1 : alloc.vec.Vec zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v2 : alloc.vec.Vec zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v4 : alloc.vec.Vec columns.Keys)
  (s8 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (loaded : store.Loaded) (digest : Array Std.U8 64#usize)
  (others : alloc.vec.Vec Std.Usize) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v5 : alloc.vec.Vec columns.Fresh)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    columns.Fresh) × (alloc.vec.Vec Std.U8)) (pairs.Pairs × session.Plan ×
    (alloc.vec.Vec columns.Fresh) × (alloc.vec.Vec Std.U8)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (p, p1, v5, out))
  | some k =>
    let place ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let own ← pairs.Pairs.party p
    let i2 ← params.WIDTH * rows
    let v6 := alloc.vec.Vec.with_capacity zq.Zq i2
    let values ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) v6
    let values1 ←
      session.Session.commit_loop0_loop0
        { start := 0#usize, «end» := params.MASKS } s5 values
    let values2 ←
      session.Session.commit_loop0_loop1
        { start := 0#usize, «end» := p1.groups } p p1.opened p1.groups 
        p1.lanes a l a1 a2 i o v v1 s s1 v2 s2 s3 s4 s5 v3 o1 o2 s6 s7 v5 v4 s8
        i1 place values1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.set place
    let label ← columns.session_label a a1 own i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.set place
    let (p2, _) ← store.Loaded.toward loaded i4
    let i5 ← session.Plan.cover p1 p1.groups 0#usize
    let fresh ← columns.Prover.draw p2 label i5
    let i6 ← params.COLUMNS * rows
    let i7 ← params.GAPS
    let i8 ← i6 + i7
    let differences := alloc.vec.Vec.with_capacity zq.Zq i8
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) values2
    let s9 := alloc.vec.Vec.deref v7
    let t ← code.encode s9
    let (fresh1, differences1) ←
      columns.Fresh.put_rows fresh 0#usize t differences
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s7
    let i9 ← session.Plan.pads p1
    let i10 ← i9 * place
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v8 i10
    let (fresh2, differences2) ←
      columns.Fresh.put_cover fresh1 rows z differences1
    let s10 := alloc.vec.Vec.deref differences2
    let bytes ← zq.pack s10 (alloc.vec.Vec.new Std.U8)
    let s11 ← lift (Array.to_slice digest)
    let s12 := alloc.vec.Vec.deref bytes
    let out1 ← pairs.Pairs.hand p place session.UPLOAD s11 s12 out
    let v9 ← alloc.vec.Vec.push v5 fresh2
    ok (cont (iter1, v9, out1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (p : pairs.Pairs) (p1 : session.Plan)
  (a : Array Std.U8 64#usize) (l : ext.Load) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i : Std.U8) (o : Option draws.Draws)
  (v : ring.Vectors) (v1 : alloc.vec.Vec zq.Zq)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v2 : alloc.vec.Vec zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (v3 : alloc.vec.Vec Std.I128) (o1 : Option matrix.Matrix)
  (o2 : Option session.Early)
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v4 : alloc.vec.Vec columns.Fresh) (v5 : alloc.vec.Vec columns.Keys)
  (s8 : moulin_core.secret.Secret (Array Std.U64 2#usize)) (i1 : Std.U64)
  (loaded : store.Loaded) (digest : Array Std.U8 64#usize)
  (others : alloc.vec.Vec Std.Usize) (rows : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (pairs.Pairs × session.Plan × (alloc.vec.Vec columns.Fresh) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v6, out1) => session.Session.commit_loop0.body p p1 a l a1 a2
      i o v v1 s s1 v2 s2 s3 s4 s5 v3 o1 o2 s6 s7 v5 s8 i1 loaded digest others
      rows iter1 v6 out1)
    (iter, v4, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::commit]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.commit
  (self : session.Session) (loaded : store.Loaded)
  (digest : Array Std.U8 64#usize) :
  Result ((alloc.vec.Vec Std.U8) × session.Session)
  := do
  let others ← session.Session.others self
  let rows ← session.Plan.rows self.plan
  let i := alloc.vec.Vec.len others
  let (p, p1, v, out) ←
    session.Session.commit_loop0 { start := 0#usize, «end» := i } self.pairs
      self.plan self.store self.load self.sid self.tossed self.stage 
      self.draws self.vectors self.weights self.keyed self.rest self.ct
      self.phase self.slots self.squares self.y self.z self.matrix self.early
      self.masks self.pads self.fresh self.keys self.verdict self.spent loaded
      digest others rows (alloc.vec.Vec.new Std.U8)
  ok (out, { self with pairs := p, plan := p1, fresh := v })

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.sample_loop0.body
  (weight : zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i
    let z1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z weight
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1
        i
    let v2 := index_mut_back z1
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.sample_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (weight : zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, s1) => session.Session.sample_loop0.body weight iter1 s1)
    (iter, s)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]: loop body 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.sample_loop1_loop0.body
  (padded : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (j : Std.Usize)
  (noise : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (sent : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128)) ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, sent))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) padded
    let i1 ← params.DEGREE * j
    let i2 ← i1 + i
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 i
    let z1 ← zq.Zq.from_big i3
    let z2 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    let sa ← zq.Zq.value z2
    let i4 ← Array.index_usize sa 0#usize
    let i5 ← 1#u64 <<< params.CUT
    let i6 ← i5 - 1#u64
    let i7 ← lift (i4 &&& i6)
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← params.CUT - 1#u32
    let i10 ← 1#i64 <<< i9
    let res ← lift (core.num.I64.wrapping_sub i8 i10)
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v2 i
    let i12 ← moulin_mpc.ring.int192.I192.low_i64 i11
    let i13 ← lift (core.num.I64.wrapping_sub i12 res)
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i14 ← params.DEGREE * j
    let i15 ← i14 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v3 i15
    let i16 ← moulin_mpc.ring.int192.I192.shr sa params.CUT
    let i17 ← moulin_mpc.ring.int192.I192.low_i128 i16
    let i18 ← params.DEGREE * j
    let i19 ← i18 + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        sent i19
    let i20 ← lift (IScalar.hcast .U128 i17)
    let sent1 := index_mut_back1 i20
    let v4 := index_mut_back i13
    let s1 := deref_mut_back v4
    ok (cont (iter1, s1, sent1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]: loop 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.sample_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (padded : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (sent : alloc.vec.Vec Std.U128) (j : Std.Usize)
  (noise : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128))
  := do
  loop
    (fun (iter1, s1, sent1) => session.Session.sample_loop1_loop0.body padded j
      noise iter1 s1 sent1)
    (iter, s, sent)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.sample_loop1.body
  (draws1 : draws.Draws)
  (padded : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (sent : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128)) ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, sent))
  | some j =>
    let c ← params.NOISE
    let noise ← draws.Draws.chain draws1 (Rust.toStr "nz") j c params.DEGREE
    let (s1, sent1) ←
      session.Session.sample_loop1_loop0
        { start := 0#usize, «end» := params.DEGREE } s padded sent j noise
    ok (cont (iter1, s1, sent1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.sample_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (draws1 : draws.Draws)
  (padded : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (sent : alloc.vec.Vec Std.U128) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U128))
  := do
  loop
    (fun (iter1, s1, sent1) => session.Session.sample_loop1.body draws1 padded
      iter1 s1 sent1)
    (iter, s, sent)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::sample]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.sample
  (self : session.Session) (loaded : store.Loaded) (draws1 : draws.Draws) :
  Result ((alloc.vec.Vec Std.U8) × session.Session)
  := do
  let n := alloc.vec.Vec.len self.plan.opened
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
      self.weights self.pairs.place
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) loaded.hat
  let f ← store.Loaded.form loaded
  let i ← params.Form.keyed f
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq) v
      { «end» := i }
  let s1 ← ring.Vectors.inner self.vectors s
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← ring.backward s2
  let v2 := deref_mut_back1 s3
  let s4 := deref_mut_back v2
  let s5 ←
    session.Session.sample_loop0 { start := 0#usize, «end» := n } s4 weight
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) s5
  let s6 := alloc.vec.Vec.deref v3
  let v4 ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone s6
  let padded ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v4
  let sent ← alloc.vec.from_elem core.clone.CloneU128 0#u128 n
  let s7 ← lift (Array.to_slice self.sid)
  let s8 ← lift (Array.to_slice (Array.make 1#usize [ s7 ]))
  let (v5, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) padded
  let (s9, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let s10 ←
    pairs.Pairs.add_zero_q self.pairs (Rust.toStr "glaze-lasting/sample") s8 s9
  let i1 ← n / params.DEGREE
  let v6 := deref_mut_back3 s10
  let padded1 := deref_mut_back2 v6
  let (s11, sent1) ←
    session.Session.sample_loop1 { start := 0#usize, «end» := i1 } self.phase
      draws1 padded1 sent
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v7
  let s13 ← ring.slots s12
  let s14 := alloc.vec.Vec.deref sent1
  ct.open_slice core.marker.CopyU128 s14
  let v8 ← session.samples self.plan
  let s15 := alloc.vec.Vec.deref sent1
  let out ←
    moulin_core.pack.Vector.write_wide v8 (alloc.vec.Vec.new Std.U8) s15
  ok (out, { self with keyed := s5, phase := s11, slots := s13 })

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.upload_loop0.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some place =>
    let s := alloc.vec.Vec.deref v
    let z ← zq.lagrange s place 0#i64
    let weights1 ← alloc.vec.Vec.push weights z
    ok (cont (iter1, weights1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.upload_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (weights : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, weights1) => session.Session.upload_loop0.body v iter1
      weights1)
    (iter, weights)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]: loop body 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.upload_loop1_loop0.body
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) g
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v l
    let i1 ← draws.near i moulin_core.field.Fp.ZERO
    let z ← zq.Zq.from_big i1
    let masks1 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes
        masks z
    ok (cont (iter1, masks1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]: loop 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.upload_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, masks1) => session.Session.upload_loop1_loop0.body g iter1
      masks1)
    (iter, masks)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.upload_loop1.body
  (i : Std.Usize) (draws1 : draws.Draws)
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some group =>
    let c ← params.LANE
    let g ← draws.Draws.chain draws1 (Rust.toStr "g") group c i
    let masks1 ←
      session.Session.upload_loop1_loop0 { start := 0#usize, «end» := i } masks
        g
    ok (cont (iter1, masks1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.upload_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (draws1 : draws.Draws)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, masks1) => session.Session.upload_loop1.body i draws1 iter1
      masks1)
    (iter, masks)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::upload]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.upload
  (loaded : store.Loaded) (pairs1 : pairs.Pairs) (plan : session.Plan)
  (sid : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize)
  (draws1 : draws.Draws) :
  Result (core.result.Result (session.Session × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) error.Abort)
  := do
  let signers ← pairs.Pairs.len pairs1
  let n := alloc.vec.Vec.len plan.opened
  let sized : Bool ←
    if loaded.store.threshold <= signers
    then ok (signers <= params.MOST_PARTIES)
    else ok false
  let b ← session.Plan.fits plan
  let b1 : Bool ←
    if b
    then
      if sized
      then do
           let i ← pairs.Pairs.party pairs1
           ok (i = loaded.store.party)
      else ok false
    else ok false
  let r ← error.check error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let l ← store.Loaded.load_name loaded
    let s := alloc.vec.Vec.deref pairs1.set
    let r1 ← store.Loaded.admits loaded l s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let weights := alloc.vec.Vec.with_capacity zq.Zq signers
      let weights1 ←
        session.Session.upload_loop0 { start := 0#usize, «end» := signers }
          pairs1.set weights
      let i ← session.Plan.pads plan
      let i1 ← signers * i
      let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i1
      let pads ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
      let s1 ← lift (Array.to_slice sid)
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) pads
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s4 ←
        pairs.Pairs.add_zero_q pairs1 (Rust.toStr "glaze-lasting/toward") s2 s3
      let i2 ← plan.lanes * plan.groups
      let v2 := alloc.vec.Vec.with_capacity zq.Zq i2
      let masks ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
      let v3 := deref_mut_back1 s4
      let pads1 := deref_mut_back v3
      let masks1 ←
        session.Session.upload_loop1 { start := 0#usize, «end» := plan.groups }
          plan.lanes draws1 masks
      let a ← store.Loaded.name loaded
      let i3 ← n / params.DEGREE
      let f ← store.Loaded.form loaded
      let i4 ← params.Form.impl.rank f
      let v4 ← ring.Vectors.new a sid i3 i4
      let c ← params.PROJECTION
      let s5 ← draws.Draws.chain draws1 (Rust.toStr "y") 0#usize c params.MASKS
      let a1 ← store.Loaded.name loaded
      let l1 ← store.Loaded.load_name loaded
      let a2 := Array.repeat 64#usize 0#u8
      let s6 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
      let s7 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
      let v5 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 n
      let s8 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) v5
      let s9 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fp)
      let s10 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fp)
      let v6 := alloc.vec.Vec.with_capacity columns.Fresh signers
      let v7 := alloc.vec.Vec.with_capacity columns.Keys signers
      let a3 := Array.repeat 2#usize 0#u64
      let s11 ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
          a3
      let (v8, s12) ←
        session.Session.sample
          {
            pairs := pairs1,
            plan,
            store := a1,
            load := l1,
            sid,
            tossed := a2,
            stage := 1#u8,
            draws := none,
            vectors := v4,
            weights := weights1,
            keyed := s6,
            rest := s7,
            ct := (alloc.vec.Vec.new zq.Zq),
            phase := s8,
            slots := s9,
            squares := s10,
            y := s5,
            z := (alloc.vec.Vec.new Std.I128),
            matrix := none,
            early := none,
            masks := masks1,
            pads := pads1,
            fresh := v6,
            keys := v7,
            verdict := s11,
            spent := 0#u64
          } loaded draws1
      let (v9, s13) ← session.Session.commit s12 loaded digest
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ v8, v9 ] : Array
          (alloc.vec.Vec Std.U8) 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ({ s13 with draws := (some draws1) }, ret))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::slots]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.impl.slots
  (self : session.Session) : Result (Slice moulin_core.field.Fp) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.slots
  ok (alloc.vec.Vec.deref v)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::uploaded]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.uploaded_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (signers : Std.U128)
  (sums : alloc.vec.Vec Std.U128) (half : zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v : alloc.vec.Vec zq.Zq) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) × (alloc.vec.Vec zq.Zq) ×
    Bool) ((moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) × (alloc.vec.Vec
    zq.Zq) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s2, v, fits))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        i
    let i2 ← params.SAMPLE_BITS
    let i3 ← signers <<< i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        i
    let i5 ← lift (UScalar.hcast .I128 i4)
    let i6 ← moulin_mpc.ring.int192.I192.from_i128 i5
    let i7 ← moulin_mpc.ring.int192.I192.shl i6 params.CUT
    let z ← zq.Zq.from_big i7
    let z1 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z half
    let v1 ← alloc.vec.Vec.push v z1
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 i
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let z3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v2 i
    let z4 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z2 z3
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s1
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v3 i
    let z5 ← zq.Zq.from_i64 i8
    let z6 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z4 z5
    let s3 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes s2
        z6
    ok (cont (iter1, s3, v1, fits && (i1 < i3)))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::uploaded]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.uploaded_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (v : alloc.vec.Vec zq.Zq)
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (signers : Std.U128)
  (sums : alloc.vec.Vec Std.U128) (half : zq.Zq) (fits : Bool) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) × (alloc.vec.Vec
    zq.Zq) × Bool)
  := do
  loop
    (fun (iter1, s3, v1, fits1) => session.Session.uploaded_loop0.body s s2
      signers sums half iter1 s3 v1 fits1)
    (iter, s1, v, fits)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::uploaded]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.uploaded_loop1.body
  (p : pairs.Pairs) (p1 : session.Plan) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (loaded : store.Loaded) (rows : Std.Usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (partners : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec columns.Keys) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    columns.Keys)) (session.Plan × (alloc.vec.Vec columns.Keys)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p1, v))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i1 ← pairs.Pairs.party p
    let label ← columns.session_label a a1 i i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let (_, verifier) ← store.Loaded.toward loaded i2
    let i3 ← session.Plan.cover p1 p1.groups 0#usize
    let keys ← columns.Verifier.draw verifier label i3
    let (v1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let i4 ← params.COLUMNS * rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)
        v1 { «end» := i4 }
    let keys1 ← columns.Verifier.take_rows verifier keys 0#usize s
    let (v2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let i5 ← params.COLUMNS * rows
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        zq.Zq) v2 { start := i5 }
    let keys2 ← columns.Verifier.take_cover verifier keys1 rows s1
    let v3 ← alloc.vec.Vec.push v keys2
    ok (cont (iter1, v3))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::uploaded]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.uploaded_loop1
  (iter : core.ops.range.Range Std.Usize) (p : pairs.Pairs) (p1 : session.Plan)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec columns.Keys) (loaded : store.Loaded) (rows : Std.Usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (partners : alloc.vec.Vec Std.Usize) :
  Result (session.Plan × (alloc.vec.Vec columns.Keys))
  := do
  loop
    (fun (iter1, v1) => session.Session.uploaded_loop1.body p p1 a a1 loaded
      rows messages partners iter1 v1)
    (iter, v)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::uploaded]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.uploaded
  (self : session.Session) (loaded : store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 1#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self1 loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← pairs.Pairs.len self1.pairs
      let signers ← lift (UScalar.cast .U128 i)
      let rows ← session.Plan.rows self1.plan
      let v ← moulin_mpc.channel.Landed.forms landed «at»
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.pack.Vector) v 0#usize
      let s ← moulin_mpc.channel.Landed.impl.common landed «at»
      let sums ← moulin_core.pack.Vector.read_wide v1 s
      let i1 ← params.CUT - 1#u32
      let i2 ← signers <<< i1
      let half ← zq.Zq.from_words i2 0#u64
      let i3 := alloc.vec.Vec.len sums
      let v2 := alloc.vec.Vec.with_capacity zq.Zq i3
      let s1 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
      let i4 := alloc.vec.Vec.len sums
      let (s2, v3, fits) ←
        session.Session.uploaded_loop0 { start := 0#usize, «end» := i4 }
          self1.keyed s1 self1.ct self1.phase signers sums half true
      let r2 ← error.check error.Abort.Form fits
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i5 ← params.COLUMNS * rows
        let i6 ← params.GAPS
        let count ← i5 + i6
        let i7 ← «at» + 1#usize
        let s3 ← moulin_mpc.channel.Landed.impl.private landed i7
        let i8 ← zq.bytes count
        let i9 ← i8 + pairs.TAG
        let r3 ←
          session.Session.read { self1 with rest := s2, ct := v3 }
            session.UPLOAD before s3 i9 count
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let partners ←
            session.Session.partners { self1 with rest := s2, ct := v3 }
          let i10 := alloc.vec.Vec.len partners
          let (p, v4) ←
            session.Session.uploaded_loop1 { start := 0#usize, «end» := i10 }
              self1.pairs self1.plan self1.store self1.sid self1.keys loaded
              rows val partners
          ok (core.result.Result.Ok (),
            {
              self1
                with
                plan := p, stage := 2#u8, rest := s2, ct := v3, keys := v4
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Abort) residual
          ok (r4, { self1 with rest := s2, ct := v3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
        ok (r3, { self1 with rest := s2, ct := v3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::project_on]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.project_on_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) («over» : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) × Std.U64)
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (moved, «over»))
  | some r =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v r
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 r
    let i2 ← moulin_mpc.ring.int192.I192.low_i128 i1
    let i3 ← lift (core.num.I128.wrapping_add i i2)
    let i4 ← params.Z_BITS - 1#u32
    let i5 ← 1#i128 <<< i4
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v2 r
    let v3 := index_mut_back i6
    let moved1 := deref_mut_back v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved1
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v4 r
    let i8 ← lift (IScalar.hcast .U128 i7)
    let i9 ← i8 >>> 64#i32
    let i10 ← params.Z_BITS - 64#u32
    let i11 ← i9 >>> i10
    let i12 ← lift (UScalar.cast .U64 i11)
    let over1 ← lift («over» ||| i12)
    ok (cont (iter1, moved1, over1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::project_on]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.project_on_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) («over» : Std.U64)
  :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) × Std.U64)
  := do
  loop
    (fun (iter1, moved1, over1) => session.Session.project_on_loop0.body s
      iter1 moved1 over1)
    (iter, moved, «over»)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::project_on]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.project_on_loop1.body
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (sent : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × (alloc.vec.Vec Std.U128)) ((alloc.vec.Vec Std.I128) ×
    (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, sent))
  | some r =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v1 r
    let i1 ← lift (IScalar.hcast .U128 i)
    let sent1 ← alloc.vec.Vec.push sent i1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) moved
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v2 r
    let i3 ← params.Z_BITS - 1#u32
    let i4 ← 1#i128 <<< i3
    let i5 ← i2 - i4
    let v3 ← alloc.vec.Vec.push v i5
    ok (cont (iter1, v3, sent1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::project_on]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.project_on_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (moved : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (sent : alloc.vec.Vec Std.U128) :
  Result ((alloc.vec.Vec Std.I128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, v1, sent1) => session.Session.project_on_loop1.body moved
      iter1 v1 sent1)
    (iter, v, sent)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::project_on]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.project_on
  (self : session.Session) (matrix1 : matrix.Matrix) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 2#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← matrix.Matrix.short matrix1
    let r1 ← error.check error.Abort.Matrix b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self1.phase
      let s := alloc.vec.Vec.deref v
      let moved ← matrix.Matrix.times matrix1 s
      let (moved1, «over») ←
        session.Session.project_on_loop0
          { start := 0#usize, «end» := params.MASKS } self1.y moved 0#u64
      let r2 ← error.check error.Abort.OwnProjection («over» = 0#u64)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I128.Insts.ZeroizeDefaultIsZeroes) moved1
        let s1 := alloc.vec.Vec.deref v1
        ct.open_slice core.marker.CopyI128 s1
        let sent := alloc.vec.Vec.with_capacity Std.U128 params.MASKS
        let (v2, sent1) ←
          session.Session.project_on_loop1
            { start := 0#usize, «end» := params.MASKS } self1.z moved1 sent
        let v3 ← moulin_core.pack.Vector.integers params.MASKS params.Z_BITS
        let s2 := alloc.vec.Vec.deref sent1
        let out ←
          moulin_core.pack.Vector.write_wide v3 (alloc.vec.Vec.new Std.U8) s2
        let s3 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
            (alloc.vec.Vec.new moulin_mpc.ring.int192.I192)
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ out ] : Array
            (alloc.vec.Vec Std.U8) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (core.result.Result.Ok ret,
          {
            self1
              with
              stage := 3#u8, y := s3, z := v2, matrix := (some matrix1)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::project]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.project
  (self : session.Session) (toss : moulin_mpc.toss.Coin) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × session.Session)
  := do
  let i := alloc.vec.Vec.len self.plan.opened
  let m ← matrix.Matrix.read toss i
  session.Session.project_on self m

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::projected]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.projected_loop.body
  (sums : alloc.vec.Vec Std.U128) (signers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (length : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × moulin_mpc.ring.int192.I192) ((alloc.vec.Vec Std.I128) ×
    moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, length))
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) sums
        r
    let i1 ← lift (UScalar.hcast .I128 i)
    let i2 ← lift (UScalar.hcast .I128 signers)
    let i3 ← params.Z_BITS - 1#u32
    let i4 ← i2 <<< i3
    let i5 ← i1 - i4
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v r
    let z ← i5 - i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v r
    let i7 ← moulin_mpc.ring.int192.I192.from_i128 z
    let i8 ← moulin_mpc.ring.int192.I192.mul_i128 i7 z
    let length1 ← moulin_mpc.ring.int192.I192.add length i8
    let v1 := index_mut_back z
    ok (cont (iter1, v1, length1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::projected]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.projected_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (sums : alloc.vec.Vec Std.U128) (signers : Std.Usize)
  (length : moulin_mpc.ring.int192.I192) :
  Result ((alloc.vec.Vec Std.I128) × moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, v1, length1) => session.Session.projected_loop.body sums
      signers iter1 v1 length1)
    (iter, v, length)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::projected]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.projected
  (self : session.Session) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 3#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← moulin_mpc.channel.Landed.forms landed «at»
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) v 0#usize
    let s ← moulin_mpc.channel.Landed.impl.common landed «at»
    let sums ← moulin_core.pack.Vector.read_wide v1 s
    let signers ← pairs.Pairs.len self1.pairs
    let (v2, length) ←
      session.Session.projected_loop
        { start := 0#usize, «end» := params.MASKS } self1.z sums signers
        moulin_mpc.ring.int192.I192.ZERO
    let i ← lift (UScalar.cast .U64 signers)
    let i1 ← i - 1#u64
    let i2 ← params.BETA_Z
    let i3 ← moulin_mpc.ring.int192.I192.mul_u64 i2 i1
    let i4 ← moulin_mpc.ring.int192.I192.less i3 length
    let r1 ← error.check error.Abort.Projection (i4 = 0#u64)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), { self1 with stage := 4#u8, z := v2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r2, { self1 with z := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::weigh]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.weigh_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (chi : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chi)
  | some _ =>
    let (z, s1) ← zq.Zq.draw s
    let chi1 ← alloc.vec.Vec.push chi z
    ok (cont (iter1, s1, chi1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::weigh]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (chi : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, s1, chi1) => session.Session.weigh_loop0.body iter1 s1 chi1)
    (iter, s, chi)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::weigh]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.weigh_loop1.body
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) weights
        i
    let z1 ← zq.Zq.Insts.CoreOpsArithNegZq.neg z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        weights i
    let weights1 := index_mut_back z1
    ok (cont (iter1, weights1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::weigh]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, weights1) => session.Session.weigh_loop1.body iter1 weights1)
    (iter, weights)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::weigh]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.weigh
  (self : session.Session) (toss : moulin_mpc.toss.Coin) :
  Result ((core.result.Result session.Early error.Abort) × session.Session)
  := do
  let s ← moulin_mpc.toss.Coin.stream toss 0#usize 0#usize
  let (seed, _) ← moulin_core.hash.Stream.bytes 64#usize s
  let s1 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 101#u8, 97#u8, 114#u8, 108#u8,
        121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s1
  let s2 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← mldsa.keccak.Xof.finish x1
  let chi ←
    session.Session.weigh_loop0 { start := 0#usize, «end» := params.MASKS } s3
      (alloc.vec.Vec.new zq.Zq)
  let (o, o1) := core.option.Option.take self.matrix
  let r ← core.option.Option.ok_or o error.Abort.State
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s4 := alloc.vec.Vec.deref chi
    let back ← matrix.Matrix.back val s4
    let s5 := alloc.vec.Vec.deref back
    let weights ← ring.Vectors.adjoint self.vectors s5
    let i := alloc.vec.Vec.len weights
    let weights1 ←
      session.Session.weigh_loop1 { start := 0#usize, «end» := i } weights
    let s6 := alloc.vec.Vec.deref weights1
    let g ← code.encode_grouped s6
    let s7 := alloc.vec.Vec.deref chi
    let t ← code.encode s7
    ok (core.result.Result.Ok
      { chi, back, lasting := (Array.make 1#usize [ g ]), fresh := t },
      { self with matrix := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Early (core.convert.FromSame error.Abort) residual
    ok (r1, { self with matrix := o1 })

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::early]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.impl.early_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v1 : alloc.vec.Vec columns.Fresh) (s : store.Store)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (t : code.Table)
  (i1 : Std.U32) (b : Bool) (z1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (l : ext.Load) (digest : Array Std.U8 64#usize)
  (a : Array code.Grouped 1#usize) (t1 : code.Table)
  (others : alloc.vec.Vec Std.Usize) (rows : Std.Usize) (weight : zq.Zq)
  (lasting : alloc.vec.Vec (Array zq.Zq 31#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let fresh ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice columns.Fresh)
        v1 k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let partner ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        31#usize)) lasting 0#usize
    let a2 ← code.dot t1 fresh.values 0#usize
    let r ← session.scaled weight a1 a2
    let a3 ← code.Table.row fresh.values rows
    let r1 ← session.scaled zq.Zq.ONE a3 r
    let s2 ← lift (Array.to_slice a)
    let (p, _) ←
      store.Loaded.toward
        {
          store := s,
          hat := s1,
          rows := t,
          marks := i1,
          owed := b,
          keys := z1,
          load := l
        } partner
    let v2 ← code.dots s2 p.tags
    let «over» ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes))) v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        «over»
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        31#usize)) v3 0#usize
    let a5 ← code.dot t1 fresh.tags 0#usize
    let tags ← session.scaled weight a4 a5
    let a6 ← code.Table.row fresh.tags rows
    let tags1 ← session.scaled zq.Zq.ONE a6 tags
    let i3 ← params.OPENED
    let i4 ← zq.bytes i3
    let i5 ← i4 + 64#usize
    let message := alloc.vec.Vec.with_capacity Std.U8 i5
    let i6 ← params.OPENED
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) r1
        { «end» := i6 }
    let message1 ← zq.pack s3 message
    let s4 ← lift (Array.to_slice digest)
    let i7 ← pairs.Pairs.party { set := v, place := i, keys := z }
    let s5 ← lift (Array.to_slice (Array.make 1#usize [ tags1 ]))
    let a7 ← columns.hash s4 i7 partner s5
    let s6 ← lift (Array.to_slice a7)
    let message2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s6
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s7 ← lift (Array.to_slice digest)
    let s8 := alloc.vec.Vec.deref message2
    let out1 ←
      pairs.Pairs.hand { set := v, place := i, keys := z } i8 session.EARLY s7
        s8 out
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) tags1
    ok (cont (iter1, out1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::early]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.impl.early_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v1 : alloc.vec.Vec columns.Fresh) (s : store.Store)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (t : code.Table)
  (i1 : Std.U32) (b : Bool) (z1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (l : ext.Load) (digest : Array Std.U8 64#usize)
  (a : Array code.Grouped 1#usize) (t1 : code.Table)
  (others : alloc.vec.Vec Std.Usize) (rows : Std.Usize) (weight : zq.Zq)
  (out : alloc.vec.Vec Std.U8) (lasting : alloc.vec.Vec (Array zq.Zq 31#usize))
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Session.impl.early_loop.body v i z v1 s s1 t
      i1 b z1 l digest a t1 others rows weight lasting iter1 out1)
    (iter, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::early]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.impl.early
  (self : session.Session) (loaded : store.Loaded)
  (toss : moulin_mpc.toss.Coin) (digest : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self1 loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, self2) ← session.Session.weigh self1 toss
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let others ← session.Session.others self2
        let rows ← session.Plan.rows self2.plan
        let weight ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
            self2.weights self2.pairs.place
        let s ← lift (Array.to_slice val.lasting)
        let lasting ← code.dots s loaded.rows
        let i := alloc.vec.Vec.len others
        let out ←
          session.Session.impl.early_loop { start := 0#usize, «end» := i }
            self2.pairs.set self2.pairs.place self2.pairs.keys self2.fresh
            loaded.store loaded.hat loaded.rows loaded.marks loaded.owed
            loaded.keys loaded.load digest val.lasting val.fresh others rows
            weight (alloc.vec.Vec.new Std.U8) lasting
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
            zq.Zq.Insts.ZeroizeDefaultIsZeroes)) lasting
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ out ] : Array
            (alloc.vec.Vec Std.U8) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (core.result.Result.Ok ret,
          { self2 with tossed := digest, stage := 5#u8, early := (some val) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r3, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::test_early]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.test_early_loop0.body
  (v : alloc.vec.Vec Std.I128) (v1 : alloc.vec.Vec zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (off : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq) zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some r =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 r
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v r
    let z1 ← zq.Zq.from_i128 i
    let z2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let off1 ← zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign off z2
    ok (cont (iter1, off1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::test_early]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.test_early_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (v1 : alloc.vec.Vec zq.Zq) (off : zq.Zq) :
  Result zq.Zq
  := do
  loop
    (fun (iter1, off1) => session.Session.test_early_loop0.body v v1 iter1
      off1)
    (iter, off)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::test_early]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.test_early_loop1.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (v1 : alloc.vec.Vec zq.Zq)
  (v2 : alloc.vec.Vec columns.Keys) (loaded : store.Loaded)
  (before : Array Std.U8 64#usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (a : Array code.Grouped 1#usize) (t : code.Table)
  (others : alloc.vec.Vec Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (Array Std.U64 2#usize))
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (off : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (Array Std.U64 2#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × zq.Zq)
    ((moulin_core.secret.Secret (Array Std.U64 2#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, failed, off))
  | some k =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let (_, verifier) ← store.Loaded.toward loaded i1
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice columns.Keys)
        v2 k
    let s1 ← lift (Array.to_slice a)
    let v3 ← code.dots s1 verifier.keys
    let «over» ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes))) v3
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 i2
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        «over»
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        31#usize)) v4 0#usize
    let a2 ← code.dot t k1.keys 0#usize
    let keys ← session.scaled z1 a1 a2
    let i3 ← session.Plan.rows p
    let a3 ← code.Table.row k1.keys i3
    let keys1 ← session.scaled zq.Zq.ONE a3 keys
    let (v5, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let s2 := alloc.vec.Vec.deref v5
    let a4 ← code.extend s2
    let a5 ← columns.Verifier.expected verifier a4 keys1
    let s3 ← lift (Array.to_slice before)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        partners k
    let i5 ← pairs.Pairs.party { set := v, place := i, keys := z }
    let s4 ← lift (Array.to_slice (Array.make 1#usize [ a5 ]))
    let hash ← columns.hash s3 i4 i5 s4
    let (_, v6) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let s5 := alloc.vec.Vec.deref v6
    let i6 ← columns.differ hash s5
    let (v7, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v7 k
    let v8 := index_mut_back i6
    let failed1 := deref_mut_back v8
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) failed1
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v9 k
    let (a6, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) s
    let i8 ← Array.index_usize a6 1#usize
    let i9 ← lift (i8 ||| i7)
    let a7 ← Array.update a6 1#usize i9
    let (v10, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8))) messages k
    let s6 := alloc.vec.Vec.deref v10
    let z2 ← code.total s6
    let off1 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign off z2
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) keys1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 31#usize
        (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes))
        (Array.make 1#usize [ a5 ])
    let s7 := deref_mut_back1 a7
    ok (cont (iter1, s7, failed1, off1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::test_early]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.test_early_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (p : session.Plan) (v1 : alloc.vec.Vec zq.Zq)
  (v2 : alloc.vec.Vec columns.Keys)
  (s : moulin_core.secret.Secret (Array Std.U64 2#usize))
  (loaded : store.Loaded) (before : Array Std.U8 64#usize)
  (messages : alloc.vec.Vec ((alloc.vec.Vec zq.Zq) × (alloc.vec.Vec Std.U8)))
  (a : Array code.Grouped 1#usize) (t : code.Table)
  (others : alloc.vec.Vec Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (failed : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (off : zq.Zq) :
  Result ((moulin_core.secret.Secret (Array Std.U64 2#usize)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) × zq.Zq)
  := do
  loop
    (fun (iter1, s1, failed1, off1) => session.Session.test_early_loop1.body v
      i z p v1 v2 loaded before messages a t others partners iter1 s1 failed1
      off1)
    (iter, s, failed, off)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::test_early]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.test_early
  (self : session.Session) (loaded : store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result store.Write error.Abort) × session.Session ×
    store.Loaded)
  := do
  let (r, self1) ← session.Session.turn self 5#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← session.Session.admitted self1 loaded
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← moulin_mpc.channel.Landed.impl.private landed «at»
      let i ← params.OPENED
      let i1 ← zq.bytes i
      let i2 ← i1 + 64#usize
      let i3 ← i2 + pairs.TAG
      let i4 ← params.OPENED
      let r2 ← session.Session.read self1 session.EARLY before s i3 i4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (o, o1) := core.option.Option.take self1.early
        let r3 ← core.option.Option.ok_or o error.Abort.State
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let others ← session.Session.others { self1 with early := o1 }
          let partners ← session.Session.partners { self1 with early := o1 }
          let i5 := alloc.vec.Vec.len partners
          let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
          let failed ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U64.Insts.ZeroizeDefaultIsZeroes) v
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) self1.pads
          let i6 ← session.Plan.pads self1.plan
          let i7 ← i6 * self1.pairs.place
          let z ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
              v1 i7
          let s1 := alloc.vec.Vec.deref val1.back
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) self1.rest
          let s2 := alloc.vec.Vec.deref v2
          let z1 ← zq.dot s1 s2
          let off ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
          let off1 ←
            session.Session.test_early_loop0
              { start := 0#usize, «end» := params.MASKS } self1.z val1.chi off
          let i8 := alloc.vec.Vec.len partners
          let (s3, failed1, off2) ←
            session.Session.test_early_loop1 { start := 0#usize, «end» := i8 }
              self1.pairs.set self1.pairs.place self1.pairs.keys self1.plan
              self1.weights self1.keys self1.verdict loaded before val
              val1.lasting val1.fresh others partners failed off1
          let i9 ← zq.Zq.any off2
          let (a, deref_mut_back) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize
              (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) s3
          let a1 ← Array.update a 0#usize i9
          let s4 := alloc.vec.Vec.deref partners
          let v3 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U64.Insts.ZeroizeDefaultIsZeroes) failed1
          let s5 := alloc.vec.Vec.deref v3
          let (w, loaded1) ← store.Loaded.mark loaded s4 s5
          let s6 := deref_mut_back a1
          ok (core.result.Result.Ok w,
            { self1 with stage := 6#u8, early := o1, verdict := s6 }, loaded1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Write (core.convert.FromSame error.Abort) residual
          ok (r4, { self1 with early := o1 }, loaded)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Write (core.convert.FromSame error.Abort) residual
        ok (r3, self1, loaded)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Write (core.convert.FromSame error.Abort) residual
      ok (r2, self1, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Write (core.convert.FromSame error.Abort) residual
    ok (r1, self1, loaded)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::crossed]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.crossed_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (phase : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phase)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let z ← zq.Zq.from_i64 i1
    let phase1 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes
        phase z
    ok (cont (iter1, phase1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::crossed]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.crossed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (phase : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, phase1) => session.Session.crossed_loop0.body s iter1 phase1)
    (iter, phase)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::crossed]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.crossed_loop1.body
  (i : Std.Usize) (weight : zq.Zq) (ct1 : alloc.vec.Vec zq.Zq)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (phase : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let first ←
      if i = 0#usize
      then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) ct1
          i1
      else ok zq.Zq.ZERO
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i1
    let z1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z weight
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) ct1 i1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
    let z3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1 i1
    let z4 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub first z3
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
    let z5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v2 i1
    let z6 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z4 z5
    let z7 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z2 z6
    let z8 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z1 z7
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) phase
    let z9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v3 i1
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) phase
    let z10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v4 i1
    let z11 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z9 z10
    let z12 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z8 z11
    let (v5, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v5
        i1
    let v6 := index_mut_back z12
    let out1 := deref_mut_back v6
    ok (cont (iter1, out1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::crossed]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.crossed_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (weight : zq.Zq)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (ct1 : alloc.vec.Vec zq.Zq)
  (keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (phase : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, out1) => session.Session.crossed_loop1.body i weight ct1 keyed
      phase iter1 out1)
    (iter, out)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::crossed]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.crossed
  (self : session.Session) (loaded : store.Loaded) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let n := alloc.vec.Vec.len self.plan.opened
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
      self.weights self.pairs.place
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) loaded.hat
  let f ← store.Loaded.form loaded
  let i ← params.Form.keyed f
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice zq.Zq)
      v { start := i }
  let out ← ring.Vectors.quadratic self.vectors s
  let ct1 ← alloc.vec.CloneVec.clone zq.Zq.Insts.CoreCloneClone self.ct
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.keyed
  let s1 := alloc.vec.Vec.deref v1
  let v2 ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone s1
  let keyed ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
  let v3 := alloc.vec.Vec.with_capacity zq.Zq n
  let phase ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v3
  let phase1 ←
    session.Session.crossed_loop0 { start := 0#usize, «end» := n } self.phase
      phase
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ct1)
  let s3 ← ring.forward s2
  let (v4, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) keyed
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v4)
  let s5 ← ring.forward s4
  let (v5, deref_mut_back3) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) phase1
  let (s6, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v5)
  let s7 ← ring.forward s6
  let v6 := deref_mut_back4 s7
  let phase2 := deref_mut_back3 v6
  let v7 := deref_mut_back2 s5
  let keyed1 := deref_mut_back1 v7
  let ct2 := deref_mut_back s3
  session.Session.crossed_loop1 { start := 0#usize, «end» := n }
    self.pairs.place weight out ct2 keyed1 phase2

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]: loop body 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.multiply_loop0_loop0.body
  (p : session.Plan)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (degree : moulin_core.field.Fp) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (session.Plan × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, s1, w))
  | some i =>
    let i1 ← params.DEGREE * j
    let slot ← i1 + i
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
        p.opened slot
    let hidden ←
      if b
      then ok moulin_core.field.Fp.ZERO
      else
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v i
        moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f degree
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg hidden
    let s2 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s1 f
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v slot
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 slot
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 hidden
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i
    let v3 := index_mut_back f4
    let w1 := deref_mut_back v3
    ok (cont (iter1, s2, w1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]: loop 1:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.multiply_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : session.Plan)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (degree : moulin_core.field.Fp) (j : Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (session.Plan × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, s2, w1) => session.Session.multiply_loop0_loop0.body p s
      degree j iter1 s2 w1)
    (iter, s1, w)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]: loop body 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.multiply_loop0_loop1.body
  (form : moulin_core.pack.Vector)
  (x : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (j : Std.Usize)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192))
  (target : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (sent : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (moulin_core.pack.Vector × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (form, sent))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) x
    let i1 ← params.DEGREE * j
    let i2 ← i1 + i
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) mask
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 i
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) target
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i
    let i4 ← draws.near i3 f
    let z1 ← zq.Zq.from_big i4
    let pf ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    let i5 ← ring.top_bits pf form.bits
    let sent1 ← alloc.vec.Vec.push sent i5
    ok (cont (iter1, sent1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]: loop 2:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.multiply_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (form : moulin_core.pack.Vector)
  (x : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (sent : alloc.vec.Vec Std.U64) (j : Std.Usize)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192))
  (target : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.pack.Vector × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sent1) => session.Session.multiply_loop0_loop1.body form x j
      mask target iter1 sent1)
    (iter, sent)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.multiply_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (draws1 : draws.Draws) (x : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (degree : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (p : session.Plan)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (form : moulin_core.pack.Vector) (sent : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Plan ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    moulin_core.pack.Vector × (alloc.vec.Vec Std.U64)) (session.Plan ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    moulin_core.pack.Vector × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, s1, form, sent))
  | some j =>
    let w ← draws.Draws.uniform_p draws1 (Rust.toStr "hm") j params.DEGREE
    let c ← params.PRODUCT
    let mask ← draws.Draws.chain draws1 (Rust.toStr "pm") j c params.DEGREE
    let (p1, s2, w1) ←
      session.Session.multiply_loop0_loop0
        { start := 0#usize, «end» := params.DEGREE } p s s1 degree j w
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w1
    let s3 := alloc.vec.Vec.deref v
    let target ← ring.from_slots s3
    let (form1, sent1) ←
      session.Session.multiply_loop0_loop1
        { start := 0#usize, «end» := params.DEGREE } form x sent j mask target
    ok (cont (iter1, p1, s2, form1, sent1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.multiply_loop0
  (iter : core.ops.range.Range Std.Usize) (p : session.Plan)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (draws1 : draws.Draws) (form : moulin_core.pack.Vector)
  (x : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (sent : alloc.vec.Vec Std.U64) (degree : moulin_core.field.Fp) :
  Result (session.Plan × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × moulin_core.pack.Vector × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, p1, s2, form1, sent1) => session.Session.multiply_loop0.body s
      draws1 x degree iter1 p1 s2 form1 sent1)
    (iter, p, s1, form, sent)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiply]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.multiply
  (self : session.Session) (loaded : store.Loaded) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 6#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self1.verdict
    let i ← Array.index_usize a 1#usize
    let r1 ← session.Session.passed self1 loaded i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 2#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) self1.verdict
      let i1 ← Array.index_usize a1 0#usize
      let r2 ← error.check error.Abort.Early (i1 = 0#u64)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (o, o1) := core.option.Option.take self1.draws
        let r3 ← core.option.Option.ok_or o error.Abort.State
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i2 ← pairs.Pairs.len self1.pairs
          let form ← session.products self1.plan i2
          let x ← session.Session.crossed { self1 with draws := o1 } loaded
          let (v, deref_mut_back) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) x
          let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
          let s1 ← ring.backward s
          let s2 ← lift (Array.to_slice self1.tossed)
          let s3 ← lift (Array.to_slice (Array.make 1#usize [ s2 ]))
          let v1 := deref_mut_back1 s1
          let x1 := deref_mut_back v1
          let (v2, deref_mut_back2) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) x1
          let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
          let s5 ←
            pairs.Pairs.add_zero_q self1.pairs (Rust.toStr "glaze-lasting/product")
              s3 s4
          let v3 := deref_mut_back3 s5
          let x2 := deref_mut_back2 v3
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) x2
          let i3 := alloc.vec.Vec.len v4
          let sent := alloc.vec.Vec.with_capacity Std.U64 i3
          let i4 ← lift (UScalar.hcast .I64 params.DEGREE)
          let degree ← moulin_core.field.Fp.from_i64 i4
          let v5 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) x2
          let i5 := alloc.vec.Vec.len v5
          let v6 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i5
          let s6 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v6
          let v7 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) x2
          let i6 := alloc.vec.Vec.len v7
          let i7 ← i6 / params.DEGREE
          let (p, s7, form1, sent1) ←
            session.Session.multiply_loop0 { start := 0#usize, «end» := i7 }
              self1.plan self1.slots s6 val form x2 sent degree
          let s8 := alloc.vec.Vec.deref sent1
          ct.open_slice core.marker.CopyU64 s8
          let s9 := alloc.vec.Vec.deref sent1
          let out ←
            moulin_core.pack.Vector.write_words form1 (alloc.vec.Vec.new
              Std.U8) s9
          let s10 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I64.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I64)
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ out ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          ok (core.result.Result.Ok ret,
            {
              self1
                with
                plan := p,
                stage := 7#u8,
                draws := o1,
                ct := (alloc.vec.Vec.new zq.Zq),
                phase := s10,
                squares := s7
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              error.Abort) residual
          ok (r4, { self1 with draws := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiplied]: loop body 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.session.Session.multiplied_loop.body
  (hidden : alloc.vec.Vec Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        hidden i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        hidden i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i2
    let v2 := index_mut_back f2
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiplied]: loop 0:
    Source: 'glaze/lasting/src/session.rs' -/
@[rust_loop]
def _root_.glaze_lasting.session.Session.multiplied_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (hidden : alloc.vec.Vec Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1) => session.Session.multiplied_loop.body hidden values
      iter1 s1)
    (iter, s)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::multiplied]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.multiplied
  (self : session.Session) (landed : moulin_mpc.channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec moulin_core.field.Fp) error.Abort)
    × session.Session)
  := do
  let (r, self1) ← session.Session.turn self 7#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← pairs.Pairs.len self1.pairs
    let hidden ← session.Plan.hidden self1.plan self1.pairs.place i
    let s ← moulin_mpc.channel.Landed.impl.private landed «at»
    let values ←
      moulin_core.pack.read_into
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s (alloc.vec.Vec.new
        moulin_core.field.Fp)
    let i1 := alloc.vec.Vec.len hidden
    let s1 ←
      session.Session.multiplied_loop { start := 0#usize, «end» := i1 }
        self1.squares hidden values
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed «at»
    ok (core.result.Result.Ok v,
      { self1 with stage := session.READY, squares := s1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec moulin_core.field.Fp) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::session::{glaze_lasting::session::Session}::squares]:
    Source: 'glaze/lasting/src/session.rs' -/
def _root_.glaze_lasting.session.Session.impl.squares
  (self : session.Session) : Result (Slice moulin_core.field.Fp) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.squares
  ok (alloc.vec.Vec.deref v)

end glaze_lasting
