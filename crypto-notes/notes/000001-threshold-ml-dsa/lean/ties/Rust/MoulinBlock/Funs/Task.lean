-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinBlock.Types
import Rust.MoulinBlock.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [moulin_block::task::KIND]
    Source: 'moulin/block/src/task.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.task.KIND : Std.U8 := 5#u8

/-- [moulin_block::task::parts]:
    Source: 'moulin/block/src/task.rs' -/
def _root_.moulin_block.task.parts
  (task1 : moulin_mpc.task.Task) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let parts ← moulin_mpc.task.Task.parts task1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ task.KIND ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) parts 1#usize
  ok (index_mut_back ret)

/-- [moulin_block::task::name]: loop body 0:
    Source: 'moulin/block/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_block.task.name_loop.body
  (listed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← i + 1#usize
    let i3 ← 64#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listed { start := i1, «end» := i3 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [moulin_block::task::name]: loop 0:
    Source: 'moulin/block/src/task.rs' -/
@[rust_loop]
def _root_.moulin_block.task.name_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (listed : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => task.name_loop.body listed iter1 all1)
    (iter, all)

/-- [moulin_block::task::name]:
    Source: 'moulin/block/src/task.rs' -/
def _root_.moulin_block.task.name
  (channel : moulin_mpc.channel.Channel) (task1 : moulin_mpc.task.Task)
  (nonces : moulin_mpc.channel.Landed) :
  Result moulin_mpc.channel.Channel
  := do
  let all ← task.parts task1
  let listed ← moulin_mpc.channel.Landed.impl.common nonces 0#usize
  let i := Slice.len listed
  let i1 ← i / 64#usize
  let all1 ← task.name_loop { start := 0#usize, «end» := i1 } all listed
  let s := alloc.vec.Vec.deref all1
  let a ← moulin_core.hash.hash_owned moulin_mpc.labels.SID s
  let s1 ← lift (Array.to_slice a)
  let s2 ← moulin_mpc.channel.Landed.all_common nonces
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let a1 ← moulin_core.hash.hash moulin_mpc.labels.VIEW s3
  ok { channel with sid := a, digest := a1 }

/-- [moulin_block::task::write]:
    Source: 'moulin/block/src/task.rs' -/
def _root_.moulin_block.task.write
  (task1 : moulin_mpc.task.Task) : Result (alloc.vec.Vec Std.U8) := do
  let v ← task.parts task1
  let s := alloc.vec.Vec.deref v
  let s1 ← moulin_core.hash.encode_owned s
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v1
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [moulin_block::task::LONGEST]
    Source: 'moulin/block/src/task.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.task.LONGEST : Std.Usize := 512#usize

/-- [moulin_block::task::BATCH]
    Source: 'moulin/block/src/task.rs' -/
@[global_simps, irreducible] def _root_.moulin_block.task.BATCH : Std.U8 := 2#u8

/-- [moulin_block::task::admit]: loop body 0:
    Source: 'moulin/block/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_block.task.admit_loop.body
  (bytes : Slice Std.U8) (spans : alloc.vec.Vec moulin_core.hash.Span)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) spans i
    let s1 ← moulin_core.hash.Span.of s bytes
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let parts1 ← alloc.vec.Vec.push parts v
    ok (cont (iter1, parts1))

/-- [moulin_block::task::admit]: loop 0:
    Source: 'moulin/block/src/task.rs' -/
@[rust_loop]
def _root_.moulin_block.task.admit_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (spans : alloc.vec.Vec moulin_core.hash.Span)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => task.admit_loop.body bytes spans iter1 parts1)
    (iter, parts)

/-- [moulin_block::task::admit]:
    Source: 'moulin/block/src/task.rs' -/
def _root_.moulin_block.task.admit
  (bytes : Slice Std.U8) :
  Result (core.result.Result moulin_mpc.task.Task moulin_mpc.error.Abort)
  := do
  let i := Slice.len bytes
  let r ←
    moulin_mpc.error.check moulin_mpc.error.Abort.Task (i <= task.LONGEST)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← moulin_core.hash.spans bytes 6#usize
    match o with
    | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Task)
    | some spans =>
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) spans 1#usize
      let s1 ← moulin_core.hash.Span.of s bytes
      let i1 := Slice.len s1
      let b : Bool ←
        if i1 = 1#usize
        then
          do
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) spans 1#usize
          let s3 ← moulin_core.hash.Span.of s2 bytes
          let i2 ← Slice.index_usize s3 0#usize
          ok (i2 = task.KIND)
        else ok false
      let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let parts := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 6#usize
        let parts1 ←
          task.admit_loop { start := 0#usize, «end» := 6#usize } bytes spans
            parts
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ task.BATCH ] : Array
            Std.U8 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) parts1 1#usize
        let parts2 := index_mut_back ret
        let s2 := alloc.vec.Vec.deref parts2
        let s3 ← moulin_core.hash.encode_owned s2
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s3
        let s4 := alloc.vec.Vec.deref v
        moulin_mpc.task.Task.admit moulin_unaided.labels.NAME s4
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
          residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_mpc.task.Task (core.convert.FromSame moulin_mpc.error.Abort)
      residual

end moulin_block
