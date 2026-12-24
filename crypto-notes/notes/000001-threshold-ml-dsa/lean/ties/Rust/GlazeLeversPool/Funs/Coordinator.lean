-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversPool.Types
import Rust.GlazeLeversPool.Funs.AllocSrcVecMod
import Rust.GlazeLeversPool.Funs.CoreSrcOption
import Rust.GlazeLeversPool.Funs.GlazeProofSrcPack
import Rust.GlazeLeversPool.Funs.Pool
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::coordinator::owes]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.owes
  (gather : Option moulin_mpc.gather.Gather) (place : Std.Usize) :
  Result Bool
  := do
  match gather with
  | none => ok false
  | some g =>
    let v ← moulin_mpc.gather.Gather.owing g
    let s := alloc.vec.Vec.deref v
    core.slice.Slice.contains core.cmp.PartialEqUsize s place

/-- [glaze_lasting_levers::coordinator::complete]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.complete
  (gather : Option moulin_mpc.gather.Gather) : Result Bool := do
  match gather with
  | none => ok false
  | some g =>
    let v ← moulin_mpc.gather.Gather.owing g
    alloc.vec.Vec.is_empty Global v

/-- [glaze_lasting_levers::coordinator::gathered]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.gathered
  (gather : Option moulin_mpc.gather.Gather) (place : Std.Usize)
  (fields : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) × (Option
    moulin_mpc.gather.Gather))
  := do
  match gather with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, none)
  | some g =>
    let (r, g1) ← moulin_mpc.gather.Gather.take g place fields
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), some g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      ok (r1, some g1)

/-- [glaze_lasting_levers::coordinator::keep_frames]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.keep_frames_loop.body
  (place : Std.Usize) (bytes : Slice Std.U8)
  (spans : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (frames : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))) (Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done frames)
  | some k =>
    let (i, _) ← Slice.index_usize spans k
    let (_, i1) ← Slice.index_usize spans k
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i1 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i2 ← lift (UScalar.cast_fromBool .Usize (k >= place))
    let i3 ← k + i2
    let (v1, index_mut_back) ← Slice.index_mut_usize frames i3
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v1 place
    let v2 := index_mut_back1 v
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting_levers::coordinator::keep_frames]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.keep_frames_loop
  (iter : core.ops.range.Range Std.Usize)
  (frames : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (place : Std.Usize)
  (bytes : Slice Std.U8) (spans : Slice (Std.Usize × Std.Usize)) :
  Result (Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, frames1) => coordinator.keep_frames_loop.body place bytes
      spans iter1 frames1)
    (iter, frames)

/-- [glaze_lasting_levers::coordinator::keep_frames]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.keep_frames
  (frames : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (place : Std.Usize)
  (bytes : Slice Std.U8) (spans : Slice (Std.Usize × Std.Usize)) :
  Result (Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len spans
  coordinator.keep_frames_loop { start := 0#usize, «end» := i } frames place
    bytes spans

/-- [glaze_lasting_levers::coordinator::add_beside]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_beside_loop.body
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (row : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Std.U8) × (Slice
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, row))
  | some l =>
    if l != place
    then
      let (v, index_mut_back) ← Slice.index_mut_usize row l
      let (v1, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
      let s := alloc.vec.Vec.deref v1
      let out1 ← glaze_lasting_samples.beside.put s out
      let s1 := index_mut_back v2
      ok (cont (iter1, out1, s1))
    else ok (cont (iter1, out, row))

/-- [glaze_lasting_levers::coordinator::add_beside]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_beside_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (row : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1, row1) => coordinator.add_beside_loop.body place iter1
      out1 row1)
    (iter, out, row)

/-- [glaze_lasting_levers::coordinator::add_beside]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_beside
  (out : alloc.vec.Vec Std.U8) (row : Slice (alloc.vec.Vec Std.U8))
  (place : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len row
  coordinator.add_beside_loop { start := 0#usize, «end» := i } out row place

/-- [glaze_lasting_levers::coordinator::add_frames]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_frames_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (frames : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (after : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) × (Slice (alloc.vec.Vec Std.U8))) ((Slice
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (frames, after))
  | some place =>
    let (v, index_mut_back) ← Slice.index_mut_usize after place
    let (v1, index_mut_back1) ← Slice.index_mut_usize frames place
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (v2, s1) ← coordinator.add_beside v s place
    let v3 := deref_mut_back s1
    let s2 := index_mut_back v2
    let s3 := index_mut_back1 v3
    ok (cont (iter1, s3, s2))

/-- [glaze_lasting_levers::coordinator::add_frames]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_frames_loop
  (iter : core.ops.range.Range Std.Usize)
  (frames : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (after : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, frames1, after1) => coordinator.add_frames_loop.body iter1
      frames1 after1)
    (iter, frames, after)

/-- [glaze_lasting_levers::coordinator::add_frames]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_frames
  (frames : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (after : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Slice (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len frames
  coordinator.add_frames_loop { start := 0#usize, «end» := i } frames after

/-- [glaze_lasting_levers::coordinator::keep]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.keep_loop.body
  (values : Slice moulin_core.field.Fp) (per : Std.Usize) (b : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (last : Slice (Option glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    glaze_proof.field.Fp))) (Slice (Option glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some k =>
    let i ← «at» + k
    let f ← Slice.index_usize values i
    let f1 ← pool.moved f
    let i1 ← b * per
    let i2 ← i1 + k
    let s ← Slice.update last i2 (some f1)
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::coordinator::keep]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.keep_loop
  (iter : core.ops.range.Range Std.Usize)
  (last : Slice (Option glaze_proof.field.Fp))
  (values : Slice moulin_core.field.Fp) (per : Std.Usize) (b : Std.Usize)
  («at» : Std.Usize) :
  Result (Slice (Option glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, last1) => coordinator.keep_loop.body values per b «at» iter1
      last1)
    (iter, last)

/-- [glaze_lasting_levers::coordinator::keep]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.coordinator.keep
  (last : Slice (Option glaze_proof.field.Fp))
  (values : Slice moulin_core.field.Fp) (per : Std.Usize) (b : Std.Usize)
  («at» : Std.Usize) :
  Result (Slice (Option glaze_proof.field.Fp))
  := do
  coordinator.keep_loop { start := 0#usize, «end» := per } last values per b
    «at»

/-- [glaze_lasting_levers::coordinator::keep_last]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.keep_last_loop.body
  (values : Slice moulin_core.field.Fp)
  (running : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (last : Slice (Option glaze_proof.field.Fp)) (layout1 : layout.Layout)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    glaze_proof.field.Fp)) × layout.Layout × Std.Usize) (Slice (Option
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let a ← Slice.index_usize running i
    let i1 ← Array.index_usize a 1#usize
    let i2 ← layout.Layout.rounds layout1
    let (last1, layout2) ←
      if i1 = i2
      then
        do
        let a1 ← Slice.index_usize running i
        let i3 ← Array.index_usize a1 0#usize
        let last2 ← coordinator.keep last values layout1.per_block i3 «at»
        ok (last2, layout1)
      else ok (last, layout1)
    let a1 ← Slice.index_usize running i
    let i3 ← Array.index_usize a1 1#usize
    let i4 ← layout.Layout.openings layout2 i3
    let at1 ← «at» + i4
    ok (cont (iter1, last1, layout2, at1))

/-- [glaze_lasting_levers::coordinator::keep_last]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.keep_last_loop
  (iter : core.ops.range.Range Std.Usize)
  (last : Slice (Option glaze_proof.field.Fp))
  (values : Slice moulin_core.field.Fp) (layout1 : layout.Layout)
  (running : Slice (Array Std.Usize 2#usize)) («at» : Std.Usize) :
  Result (Slice (Option glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, last1, layout2, at1) => coordinator.keep_last_loop.body values
      running iter1 last1 layout2 at1)
    (iter, last, layout1, «at»)

/-- [glaze_lasting_levers::coordinator::keep_last]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.keep_last
  (last : Slice (Option glaze_proof.field.Fp))
  (values : Slice moulin_core.field.Fp) (layout1 : layout.Layout)
  (running : Slice (Array Std.Usize 2#usize)) (first : Std.Usize) :
  Result (Slice (Option glaze_proof.field.Fp))
  := do
  let i := Slice.len running
  coordinator.keep_last_loop { start := 0#usize, «end» := i } last values
    layout1 running first

/-- [glaze_lasting_levers::coordinator::fronts]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.fronts_loop.body
  (listed : Slice Std.U8) («private» : Slice (alloc.vec.Vec Std.U8))
  (common : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place =>
    let reply ← alloc.slice.Slice.to_vec core.clone.CloneU8 listed
    let v ← Slice.index_usize «private» place
    let s := alloc.vec.Vec.deref v
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
    let reply2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply1 common
    let out1 ← alloc.vec.Vec.push out reply2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::coordinator::fronts]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.fronts_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8)) (common : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.fronts_loop.body listed «private» common
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::fronts]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.fronts
  (listed : Slice Std.U8) («private» : Slice (alloc.vec.Vec Std.U8))
  (common : Slice Std.U8) (size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) size
  coordinator.fronts_loop { start := 0#usize, «end» := size } listed «private»
    common out

/-- [glaze_lasting_levers::coordinator::add_word]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_word_loop.body
  (word : Bool) (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some place =>
    let (v, index_mut_back) ← Slice.index_mut_usize replies place
    let i ← lift (UScalar.cast_fromBool .U8 word)
    let v1 ← alloc.vec.Vec.push v i
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::coordinator::add_word]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_word_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (word : Bool) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => coordinator.add_word_loop.body word iter1
      replies1)
    (iter, replies)

/-- [glaze_lasting_levers::coordinator::add_word]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_word
  (replies : Slice (alloc.vec.Vec Std.U8)) (word : Bool) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  coordinator.add_word_loop { start := 0#usize, «end» := i } replies word

/-- [glaze_lasting_levers::coordinator::add_after]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_after_loop.body
  (after : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some place =>
    let (v, index_mut_back) ← Slice.index_mut_usize replies place
    let v1 ← Slice.index_usize after place
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_lasting_levers::coordinator::add_after]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_after_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (after : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => coordinator.add_after_loop.body after iter1
      replies1)
    (iter, replies)

/-- [glaze_lasting_levers::coordinator::add_after]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_after
  (replies : Slice (alloc.vec.Vec Std.U8))
  (after : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  coordinator.add_after_loop { start := 0#usize, «end» := i } replies after

/-- [glaze_lasting_levers::coordinator::take_off]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.take_off_loop.body
  (first : Std.Usize) (off : Slice moulin_core.field.Fp)
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let i ← first + x
    let f ← Slice.index_usize values i
    let i1 ← Slice.index_usize places x
    let f1 ← Slice.index_usize off i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let i2 ← first + x
    let s ← Slice.update values i2 f2
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::coordinator::take_off]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.take_off_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (first : Std.Usize) (off : Slice moulin_core.field.Fp)
  (places : Slice Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => coordinator.take_off_loop.body first off places
      iter1 values1)
    (iter, values)

/-- [glaze_lasting_levers::coordinator::take_off]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.take_off
  (values : Slice moulin_core.field.Fp) (first : Std.Usize)
  (off : Slice moulin_core.field.Fp) (places : Slice Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len places
  coordinator.take_off_loop { start := 0#usize, «end» := i } values first off
    places

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::open]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.open
  (self : coordinator.Pool) : Result coordinator.Pool := do
  let stage ← pool.Request.stage self.request self.round
  let v ← pool.Request.fields self.request self.round
  let p ←
    moulin_mpc.parties.Parties.Insts.CoreCloneClone.clone self.channel.parties
  let g ← moulin_mpc.gather.Gather.new v p
  let b ← pool.Stage.Insts.CoreCmpPartialEqStage.eq stage pool.Stage.Upload
  let (r, o) ←
    if b
    then
      do
      let i := alloc.vec.Vec.len self.request.set
      let s ← session.Sums.new self.request.plan i
      ok (self.request, some s)
    else ok (self.request, self.sums)
  let b1 ← pool.Stage.Insts.CoreCmpPartialEqStage.eq stage pool.Stage.Chain
  if b1
  then
    let i ← chain.Chain.values self.chain r.layout
    let v1 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO i
    let b2 ← chain.Chain.first self.chain
    if b2
    then
      let i1 := alloc.vec.Vec.len r.set
      let c ← session.Carries.new r.plan i1
      ok
        {
          self
            with
            request := r,
            gather := (some g),
            sums := o,
            carries := (some c),
            values := v1
        }
    else
      ok
        {
          self
            with
            request := r,
            gather := (some g),
            sums := o,
            carries := none,
            values := v1
        }
  else ok { self with request := r, gather := (some g), sums := o }

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::new]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.new
  (request : pool.Request) :
  Result (coordinator.Pool × (alloc.vec.Vec Std.U8))
  := do
  let task ← pool.Request.task request
  let size := alloc.vec.Vec.len request.set
  let r ← pool.Request.Insts.CoreCloneClone.clone request
  let t ← pool.Request.task request
  let c ← moulin_mpc.channel.Channel.coordinator t 0#usize none
  let c1 ← chain.Chain.new request.layout request.ahead
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) size
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec core.clone.CloneU8)) v size
  let i ← layout.Layout.coins request.layout
  let v2 ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      glaze_proof.field.Fp.Insts.CoreCloneClone) none i
  let out ←
    coordinator.Pool.open
      {
        request := r,
        channel := c,
        round := 0#usize,
        chain := c1,
        gather := none,
        sums := none,
        carries := none,
        values := (alloc.vec.Vec.new moulin_core.field.Fp),
        frames := v1,
        closed := none,
        last := v2
      }
  let v3 ← moulin_mpc.task.Task.write task
  ok (out, v3)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::take_bits]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.take_bits
  (self : coordinator.Pool) (bits : Slice Std.U8) :
  Result (Bool × coordinator.Pool)
  := do
  match self.carries with
  | none => ok (true, self)
  | some carries =>
    let (b, carries1) ← session.Carries.take carries bits
    ok (b, { self with carries := (some carries1) })

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::take_values]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.Pool.take_values_loop.body
  (values : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 := index_mut_back f2
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::take_values]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.Pool.take_values_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, v1) => coordinator.Pool.take_values_loop.body values iter1 v1)
    (iter, v)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::take_values]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.take_values
  (self : coordinator.Pool) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    coordinator.Pool)
  := do
  let i := alloc.vec.Vec.len self.values
  let form ← moulin_core.pack.Vector.values i
  let size := alloc.vec.Vec.len self.request.set
  let b := core.option.Option.is_some self.carries
  let bits ← if b
             then session.sent_bits self.request.plan size
             else ok 0#usize
  let i1 := Slice.len message
  let s ← lift (Array.to_slice (Array.make 1#usize [ form ]))
  let i2 ← moulin_core.pack.len s
  let i3 ← bits + i2
  let b1 : Bool ←
    if i1 = i3
    then
      do
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ form ]))
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
          { start := bits }
      moulin_core.pack.fits s1 s2
    else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := bits }
    let (b2, self1) ← coordinator.Pool.take_bits self s1
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (r2, o) ← coordinator.gathered self1.gather place s2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
            { start := bits }
        let values ←
          moulin_core.pack.read_into
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
            (alloc.vec.Vec.new moulin_core.field.Fp)
        let i4 := alloc.vec.Vec.len values
        let v ←
          coordinator.Pool.take_values_loop { start := 0#usize, «end» := i4 }
            self1.values values
        ok (core.result.Result.Ok (), { self1 with gather := o, values := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
        ok (r3, { self1 with gather := o })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::take_upload]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.take_upload
  (self : coordinator.Pool) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    coordinator.Pool)
  := do
  let size := alloc.vec.Vec.len self.request.set
  let v ← pool.Request.fields self.request self.round
  let s := alloc.vec.Vec.deref v
  let sent ← moulin_mpc.wire.sent_by s self.channel.parties place
  let s1 := alloc.vec.Vec.deref sent
  let cut ← moulin_core.pack.len s1
  let i ← session.sent_samples self.request.plan
  let «end» ← cut + i
  let i1 := Slice.len message
  let b : Bool ←
    if «end» <= i1
    then
      do
      let s2 := alloc.vec.Vec.deref sent
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
          { «end» := cut }
      moulin_core.pack.fits s2 s3
    else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
        { start := «end» }
    let i2 ← size - 1#usize
    let o ← glaze_lasting_samples.beside.spans s2 i2
    let r1 ← core.option.Option.ok_or o glaze_lasting.error.Abort.Form
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match self.sums with
      | none =>
        ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
      | some sums =>
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
            { start := cut, «end» }
        let (b1, sums1) ← session.Sums.take sums s3
        let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
              { «end» := cut }
          let (r3, o1) ← coordinator.gathered self.gather place s4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (s5, deref_mut_back) ←
              lift (alloc.vec.Vec.deref_mut self.frames)
            let s6 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
                { start := «end» }
            let s7 := alloc.vec.Vec.deref val
            let s8 ← coordinator.keep_frames s5 place s6 s7
            let v1 := deref_mut_back s8
            ok (core.result.Result.Ok (),
              { self with gather := o1, sums := (some sums1), frames := v1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
            ok (r4, { self with gather := o1, sums := (some sums1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
          ok (r3, { self with sums := (some sums1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::take]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.take
  (self : coordinator.Pool) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    coordinator.Pool)
  := do
  let i := alloc.vec.Vec.len self.request.set
  let b ← if place < i
          then coordinator.owes self.gather place
          else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b1 := core.option.Option.is_some self.sums
    if b1
    then coordinator.Pool.take_upload self place message
    else
      let s ← pool.Request.stage self.request self.round
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          pool.Stage.Insts.CoreCmpPartialEqStage s pool.Stage.Chain
      if b2
      then
        let (r1, o) ← coordinator.gathered self.gather place message
        ok (r1, { self with gather := o })
      else coordinator.Pool.take_values self place message
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::carried]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.Pool.carried_loop.body
  (r : pool.Request) (off : alloc.vec.Vec moulin_core.field.Fp)
  (squared : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (pool.Request × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, v))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        squared i
    let places ← program.square_places r.layout i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i2 := alloc.vec.Vec.len places
    let i3 ← i * i2
    let s1 := alloc.vec.Vec.deref off
    let s2 := alloc.vec.Vec.deref places
    let s3 ← coordinator.take_off s i3 s1 s2
    let v1 := deref_mut_back s3
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::carried]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.Pool.carried_loop
  (iter : core.ops.range.Range Std.Usize) (r : pool.Request)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (off : alloc.vec.Vec moulin_core.field.Fp)
  (squared : alloc.vec.Vec Std.Usize) :
  Result (pool.Request × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, v1) => coordinator.Pool.carried_loop.body r off squared iter1
      v1)
    (iter, v)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::carried]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.carried
  (self : coordinator.Pool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Pool)
  := do
  let (o, o1) := core.option.Option.take self.carries
  match o with
  | none =>
    let i := alloc.vec.Vec.len self.request.set
    let «private» ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) i
    ok («private», { self with carries := o1 })
  | some carries =>
    let p ← session.Carries.close carries
    let squared ← chain.Chain.squared self.chain
    let (off, «private») := p
    let i := alloc.vec.Vec.len squared
    let (r, v) ←
      coordinator.Pool.carried_loop { start := 0#usize, «end» := i }
        self.request self.values off squared
    ok («private», { self with request := r, carries := o1, values := v })

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::beside]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.beside
  (self : coordinator.Pool) :
  Result (((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ×
    coordinator.Pool)
  := do
  let size := alloc.vec.Vec.len self.request.set
  let (o, o1) := core.option.Option.take self.sums
  match o with
  | none =>
    let s ← pool.Request.stage self.request self.round
    let b ← pool.Stage.Insts.CoreCmpPartialEqStage.eq s pool.Stage.Chain
    if b
    then
      let v ← chain.Chain.squared self.chain
      let i := alloc.vec.Vec.len v
      let i1 ← i * self.request.layout.per_block
      let i2 ← layout.Layout.sources self.request.layout
      let first ← i1 * i2
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.last)
      let s2 := alloc.vec.Vec.deref self.values
      let v1 ← chain.Chain.running self.chain
      let s3 := alloc.vec.Vec.deref v1
      let s4 ← coordinator.keep_last s1 s2 self.request.layout s3 first
      let v2 := deref_mut_back s4
      let (after, self1) ←
        coordinator.Pool.carried { self with sums := o1, last := v2 }
      let s5 := alloc.vec.Vec.deref self1.values
      let v3 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5
      ok ((v3, after), self1)
    else
      let v ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) size
      ok ((alloc.vec.Vec.new Std.U8, v), { self with sums := o1 })
  | some sums =>
    let (common, after) ← session.Sums.close sums
    let s := alloc.vec.Vec.deref common
    let a ← chain.fold self.channel.digest s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.frames)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut after)
    let (s3, s4) ← coordinator.add_frames s1 s2
    let after1 := deref_mut_back1 s4
    let v := deref_mut_back s3
    ok ((common, after1),
      {
        self
          with
          channel := { self.channel with digest := a }, sums := o1, frames := v
      })

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::close]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.close
  (self : coordinator.Pool) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    coordinator.Pool)
  := do
  let b ← coordinator.complete self.gather
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.gather
    let r1 ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let size := alloc.vec.Vec.len self.request.set
      let (landed, «private») ←
        moulin_mpc.gather.Gather.close val (alloc.vec.Vec.new (alloc.vec.Vec
          moulin_core.field.Fp))
      let c ← moulin_mpc.channel.Channel.absorb self.channel landed
      let ((common, after), self1) ←
        coordinator.Pool.beside { self with channel := c, gather := o1 }
      let s ← moulin_mpc.channel.Landed.all_common landed
      let s1 := alloc.vec.Vec.deref «private»
      let s2 := alloc.vec.Vec.deref common
      let v ← coordinator.fronts s s1 s2 size
      ok (core.result.Result.Ok (), { self1 with closed := (some (v, after)) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, { self with gather := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::idle]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.idle (self : coordinator.Pool) : Result Bool := do
  let b ← chain.Chain.empty self.chain
  if b
  then chain.Chain.waits self.chain
  else ok false

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::waiting]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.waiting (self : coordinator.Pool) : Result Bool := do
  ok (core.option.Option.is_some self.closed)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::takes_word]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.takes_word (self : coordinator.Pool) : Result Bool := do
  let b ← coordinator.Pool.waiting self
  if b
  then
    let s ← pool.Request.stage self.request self.round
    let b1 ← pool.Stage.Insts.CoreCmpPartialEqStage.eq s pool.Stage.Chain
    if b1
    then chain.Chain.waits self.chain
    else ok false
  else ok false

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::may]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.may
  (self : coordinator.Pool) (word : Bool) : Result Bool := do
  if word
  then coordinator.Pool.takes_word self
  else let b ← coordinator.Pool.idle self
       ok (¬ b)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::replies]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.replies
  (self : coordinator.Pool) (word : Bool) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × coordinator.Pool)
  := do
  let s ← pool.Request.stage self.request self.round
  let chained ← pool.Stage.Insts.CoreCmpPartialEqStage.eq s pool.Stage.Chain
  let b ← coordinator.Pool.may self word
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.closed
    let r1 ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (replies, after) := val
      let (o2, replies1) ←
        if chained
        then
          do
          let b1 ← chain.Chain.waits self.chain
          let v ←
            if b1
            then
              do
              let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut replies)
              let s2 ← coordinator.add_word s1 word
              ok (deref_mut_back s2)
            else ok replies
          ok (o1, v)
        else ok (o1, replies)
      let (c, c1) ←
        if chained
        then
          do
          let v ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) replies1 0#usize
          let s1 := alloc.vec.Vec.deref v
          let a ← chain.fold self.channel.digest s1
          let c2 ← chain.Chain.advance self.chain word
          ok ({ self.channel with digest := a }, c2)
        else ok (self.channel, self.chain)
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut replies1)
      let s2 := alloc.vec.Vec.deref after
      let s3 ← coordinator.add_after s1 s2
      let i ← self.round + 1#usize
      let b1 ← chain.Chain.over c1
      if b1
      then
        let replies2 := deref_mut_back s3
        ok (core.result.Result.Ok replies2,
          { self with channel := c, round := i, chain := c1, closed := o2 })
      else
        let self1 ←
          coordinator.Pool.open
            { self with channel := c, round := i, chain := c1, closed := o2 }
        let replies2 := deref_mut_back s3
        ok (core.result.Result.Ok replies2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, { self with closed := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::over]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.over (self : coordinator.Pool) : Result Bool := do
  chain.Chain.over self.chain

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::ready]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.ready
  (self : coordinator.Pool) (block : Std.Usize) : Result Bool := do
  if block < self.request.layout.blocks
  then
    let i ← block * self.request.layout.per_block
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        glaze_proof.field.Fp)) self.last i
    ok (core.option.Option.is_some o)
  else ok false

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Pool}::public]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Pool.public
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

/-- [glaze_lasting_levers::coordinator::commit_request]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.commit_request
  (pool1 : glaze_joined.pool.Public) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  glaze_joined.coordinator.commit_request pool1 block

/-- [glaze_lasting_levers::coordinator::score_of]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.score_of
  (pick : Option glaze_joined.steer.Pick) : Result (Option Std.U64) := do
  match pick with
  | none => ok none
  | some p => ok (some p.score)

/-- [glaze_lasting_levers::coordinator::add_values]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_values_loop.body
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

/-- [glaze_lasting_levers::coordinator::add_values]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_values_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_proof.field.Fp)
  (values : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_values_loop.body values iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_levers::coordinator::add_values]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_values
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

/-- [glaze_lasting_levers::coordinator::totals]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.totals_loop.body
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

/-- [glaze_lasting_levers::coordinator::totals]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.totals_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, sums1) => coordinator.totals_loop.body replies iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_levers::coordinator::totals]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.totals
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let sums ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO count
  let i := Slice.len replies
  coordinator.totals_loop { start := 0#usize, «end» := i } replies sums

/-- [glaze_lasting_levers::coordinator::passes]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.passes
  (g : glaze_joined.keys.Group) (sum : glaze_proof.field.Fp)
  (last : Option glaze_proof.field.Fp) :
  Result Bool
  := do
  match last with
  | none => ok false
  | some last1 =>
    let s ← lift (Array.to_slice (Array.make 2#usize [ sum, last1 ]))
    glaze_joined.wire.in_window g s

/-- [glaze_lasting_levers::coordinator::in_window]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.in_window_loop.body
  (g : glaze_joined.keys.Group) (picks : Slice (Option Std.U64))
  (sums : Slice glaze_proof.field.Fp)
  (last : Slice (Option glaze_proof.field.Fp)) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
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
      let f ← Slice.index_usize sums k
      let i ← first + k
      let o2 ← Slice.index_usize last i
      let b1 ← coordinator.passes g f o2
      if b1
      then let out1 ← alloc.vec.Vec.push out k
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [glaze_lasting_levers::coordinator::in_window]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.in_window_loop
  (iter : core.ops.range.Range Std.Usize) (g : glaze_joined.keys.Group)
  (picks : Slice (Option Std.U64)) (sums : Slice glaze_proof.field.Fp)
  (last : Slice (Option glaze_proof.field.Fp)) (first : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.in_window_loop.body g picks sums last
      first iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::in_window]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.in_window
  (g : glaze_joined.keys.Group) (picks : Slice (Option Std.U64))
  (sums : Slice glaze_proof.field.Fp)
  (last : Slice (Option glaze_proof.field.Fp)) (first : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len sums
  coordinator.in_window_loop { start := 0#usize, «end» := i } g picks sums last
    first (alloc.vec.Vec.new Std.Usize)

/-- [glaze_lasting_levers::coordinator::first_least]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.first_least_loop.body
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

/-- [glaze_lasting_levers::coordinator::first_least]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.first_least_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option Std.U64))
  (passing : Slice Std.Usize) (best : Option Std.Usize) (least : Std.U64) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, best1, least1) => coordinator.first_least_loop.body picks
      passing iter1 best1 least1)
    (iter, best, least)

/-- [glaze_lasting_levers::coordinator::first_least]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.first_least
  (picks : Slice (Option Std.U64)) (passing : Slice Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len passing
  coordinator.first_least_loop { start := 0#usize, «end» := i } picks passing
    none core.num.U64.MAX

/-- [glaze_lasting_levers::coordinator::sized]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.sized_loop.body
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

/-- [glaze_lasting_levers::coordinator::sized]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (least : Std.Usize) (exact : Bool)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.sized_loop.body replies least exact iter1
      ok2)
    (iter, ok1)

/-- [glaze_lasting_levers::coordinator::sized]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.sized
  (replies : Slice (alloc.vec.Vec Std.U8)) (least : Std.Usize) (exact : Bool) :
  Result Bool
  := do
  let i := Slice.len replies
  coordinator.sized_loop { start := 0#usize, «end» := i } replies least exact
    true

/-- [glaze_lasting_levers::coordinator::add_parts]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_parts_loop.body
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

/-- [glaze_lasting_levers::coordinator::add_parts]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_parts_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_parts_loop.body replies «from» «to»
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::add_parts]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_parts
  (out : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.add_parts_loop { start := 0#usize, «end» := i } out replies
    «from» «to»

/-- [glaze_lasting_levers::coordinator::summed]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.summed_loop.body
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

/-- [glaze_lasting_levers::coordinator::summed]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.summed_loop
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

/-- [glaze_lasting_levers::coordinator::summed]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.summed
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

/-- [glaze_lasting_levers::coordinator::add_checks]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_checks_loop.body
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

/-- [glaze_lasting_levers::coordinator::add_checks]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_checks_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (each : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_checks_loop.body replies place each
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::add_checks]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_checks
  (out : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (place : Std.Usize) (each : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.add_checks_loop { start := 0#usize, «end» := i } out replies
    place each

/-- [glaze_lasting_levers::coordinator::parts]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.parts_loop.body
  (reply : Slice Std.U8) (cut : Std.Usize)
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (handed : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done handed)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans i
    let i2 ← cut + i1
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) spans i
    let i4 ← cut + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := i2, «end» := i4 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let handed1 ← alloc.vec.Vec.push handed v
    ok (cont (iter1, handed1))

/-- [glaze_lasting_levers::coordinator::parts]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.parts_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (cut : Std.Usize) (spans : alloc.vec.Vec (Std.Usize × Std.Usize))
  (handed : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, handed1) => coordinator.parts_loop.body reply cut spans iter1
      handed1)
    (iter, handed)

/-- [glaze_lasting_levers::coordinator::parts]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.parts
  (reply : Slice Std.U8) («end» : Std.Usize) (cut : Std.Usize)
  (count : Std.Usize) :
  Result (Option coordinator.Parts)
  := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
      { start := cut }
  let o ← glaze_lasting_samples.beside.spans s count
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let handed ←
      coordinator.parts_loop { start := 0#usize, «end» := i } reply cut val
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := «end», «end» := cut }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    ok (some { listed := v, handed })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      coordinator.Parts residual

/-- [glaze_lasting_levers::coordinator::proofs]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.proofs_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («end» : Std.Usize)
  (cut : Std.Usize) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec coordinator.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Parts)) (Option (alloc.vec.Vec coordinator.Parts)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some l =>
    let v ← Slice.index_usize replies l
    let s := alloc.vec.Vec.deref v
    let o1 ← coordinator.parts s «end» cut count
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec coordinator.Parts) residual
      ok (done o2)

/-- [glaze_lasting_levers::coordinator::proofs]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.proofs_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («end» : Std.Usize)
  (cut : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec coordinator.Parts)
  :
  Result (Option (alloc.vec.Vec coordinator.Parts))
  := do
  loop
    (fun (iter1, out1) => coordinator.proofs_loop.body replies «end» cut count
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::proofs]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.proofs
  (replies : Slice (alloc.vec.Vec Std.U8)) («end» : Std.Usize)
  (cut : Std.Usize) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec coordinator.Parts))
  := do
  let i := Slice.len replies
  coordinator.proofs_loop { start := 0#usize, «end» := i } replies «end» cut
    count (alloc.vec.Vec.new coordinator.Parts)

/-- [glaze_lasting_levers::coordinator::add_proofs]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_proofs_loop0.body
  (proofs : Slice coordinator.Parts) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize places i
    let p ← Slice.index_usize proofs i1
    let s := alloc.vec.Vec.deref p.listed
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::coordinator::add_proofs]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_proofs_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (proofs : Slice coordinator.Parts) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_proofs_loop0.body proofs places iter1
      out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::add_proofs]: loop body 1:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.add_proofs_loop1.body
  (proofs : Slice coordinator.Parts) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize places i
    let p ← Slice.index_usize proofs i1
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) p.handed i
    let s := alloc.vec.Vec.deref v
    let out1 ← glaze_lasting_samples.beside.put s out
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::coordinator::add_proofs]: loop 1:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.add_proofs_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (proofs : Slice coordinator.Parts) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_proofs_loop1.body proofs places iter1
      out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::add_proofs]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.add_proofs
  (out : alloc.vec.Vec Std.U8) (proofs : Slice coordinator.Parts)
  (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len places
  let out1 ←
    coordinator.add_proofs_loop0 { start := 0#usize, «end» := i } out proofs
      places
  let i1 := Slice.len places
  coordinator.add_proofs_loop1 { start := 0#usize, «end» := i1 } out1 proofs
    places

/-- [glaze_lasting_levers::coordinator::checks]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.checks (t : Std.Usize) : Result Std.Usize := do
  if t = 0#usize
  then ok 0#usize
  else let i ← t - 1#usize
       let i1 ← check.BYTES
       i * i1

/-- [glaze_lasting_levers::coordinator::requests]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.requests_loop.body
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (proofs : Slice coordinator.Parts) (threshold : Std.Usize) (t : Std.Usize)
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
    let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
    let i ← check.BYTES
    let request1 ← coordinator.add_checks request replies place i
    let v ← glaze_lasting.strings.verified place t threshold
    let s := alloc.vec.Vec.deref v
    let request2 ← coordinator.add_proofs request1 proofs s
    let out1 ← alloc.vec.Vec.push out request2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::coordinator::requests]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.requests_loop
  (iter : core.ops.range.Range Std.Usize) (head : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (proofs : Slice coordinator.Parts)
  (threshold : Std.Usize) (t : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.requests_loop.body head replies proofs
      threshold t iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::coordinator::requests]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.requests
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (proofs : Slice coordinator.Parts) (threshold : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let t := Slice.len replies
  let i := Slice.len replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  coordinator.requests_loop { start := 0#usize, «end» := t } head replies
    proofs threshold t out

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::new]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.new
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
        proofs := (alloc.vec.Vec.new coordinator.Parts)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      coordinator.Block residual

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::reveal_request]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.reveal_request
  (self : coordinator.Block) : Result (alloc.vec.Vec Std.U8) := do
  glaze_joined.coordinator.Block.reveal_request self.inner

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::take_seeds]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.take_seeds
  (self : coordinator.Block) (message : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Bool × coordinator.Block)
  := do
  let (b, b1) ←
    glaze_joined.coordinator.Block.take_seeds self.inner message replies
  ok (b, { self with inner := b1 })

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::steer]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.steer
  (self : coordinator.Block) (k : Std.Usize) :
  Result (Option glaze_joined.steer.Pick)
  := do
  glaze_joined.coordinator.Block.steer self.inner k

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::score_request]: loop body 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.coordinator.Block.score_request_loop.body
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

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::score_request]: loop 0:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.coordinator.Block.score_request_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec (Option Std.U64))
  (picks : alloc.vec.Vec (Option glaze_joined.steer.Pick)) :
  Result (alloc.vec.Vec (Option Std.U64))
  := do
  loop
    (fun (iter1, v1) => coordinator.Block.score_request_loop.body picks iter1
      v1)
    (iter, v)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::score_request]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.score_request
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

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::take_scores]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.take_scores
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

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::passing]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.passing
  (self : coordinator.Block) (pool1 : coordinator.Pool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
  if pool1.request.layout.per_block != gp.row.core.per_block
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    let b ← coordinator.Pool.ready pool1 self.block
    if b
    then
      let s := alloc.vec.Vec.deref self.picks
      let s1 := alloc.vec.Vec.deref self.sums
      let s2 := alloc.vec.Vec.deref pool1.last
      let gp1 ←
        glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref
          self.group
      let i ← self.block * gp1.row.core.per_block
      coordinator.in_window self.group s s1 s2 i
    else ok (alloc.vec.Vec.new Std.Usize)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::call]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.call
  (self : coordinator.Block) (pool1 : coordinator.Pool) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.picks
  let v ← coordinator.Block.passing self pool1
  let s1 := alloc.vec.Vec.deref v
  coordinator.first_least s s1

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::prove_request]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.prove_request
  (self : coordinator.Block) (k : Std.Usize) (group : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← glaze_joined.coordinator.Block.prove_request self.inner k
  let i ← lift (UScalar.cast .U16 group)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::weigh_request]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.weigh_request
  (self : coordinator.Block) (pool1 : coordinator.Pool)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Option (alloc.vec.Vec Std.U8)) × coordinator.Block)
  := do
  let count ← claims.Lanes.count pool1.request.layout
  let i ← glaze_proof.pack.fp_bytes count
  let «end» ← glaze_joined.wire.LINK + i
  let i1 ← pool.Request.listed pool1.request self.group
  let cut ← «end» + i1
  let i2 := Slice.len replies
  if i2 != self.size
  then ok (none, self)
  else
    let b ← coordinator.sized replies cut false
    if b
    then
      let o ← coordinator.summed replies glaze_joined.wire.LINK count
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.head
        let gp ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref
            self.group
        let i3 ← gp.row.core.t - 1#usize
        let o1 ← coordinator.proofs replies «end» cut i3
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let out1 ←
            coordinator.add_parts out replies 0#usize glaze_joined.wire.LINK
          let s := alloc.vec.Vec.deref val
          let v ← glaze_joined.wire.put_fps s
          let s1 := alloc.vec.Vec.deref v
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
          ok (some out2, { self with proofs := val1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o2 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (alloc.vec.Vec Std.U8) residual
          ok (o2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U8) residual
        ok (o1, self)
    else ok (none, self)

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::answer_requests]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.answer_requests
  (self : coordinator.Block) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let «end» ← coordinator.checks self.size
  let i := Slice.len replies
  if i != self.size
  then ok none
  else
    let i1 := alloc.vec.Vec.len self.proofs
    if i1 != self.size
    then ok none
    else
      let b ← coordinator.sized replies «end» true
      if b
      then
        let s := alloc.vec.Vec.deref self.head
        let s1 := alloc.vec.Vec.deref self.proofs
        let gp ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref
            self.group
        let v ← coordinator.requests s replies s1 gp.row.core.t
        ok (some v)
      else ok none

/-- [glaze_lasting_levers::coordinator::{glaze_lasting_levers::coordinator::Block<'a>}::combine]:
    Source: 'glaze/lasting-levers/src/coordinator.rs' -/
def _root_.glaze_lasting_levers.coordinator.Block.combine
  (self : coordinator.Block) (k : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  glaze_joined.coordinator.Block.combine self.inner k replies

end glaze_lasting_levers
