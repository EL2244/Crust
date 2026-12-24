-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Accept
import Rust.AllLive.Funs.Pack
import Rust.AllLive.Funs.Params
import Rust.AllLive.Funs.Steer
import Rust.AllLive.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::group::{all_live::group::Group}::mu]:
    Source: 'all-live/src/group.rs' -/
def _root_.all_live.group.Group.mu
  (self : group.Group) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (core.result.Result.Err Abort.Refused)
  else
    let s ← lift (Array.to_slice self.key.tr)
    let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let head1 ← alloc.vec.Vec.push head 0#u8
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let head2 ← alloc.vec.Vec.push head1 i2
    let head3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head2 ctx
    let s1 := alloc.vec.Vec.deref head3
    let a ← hash.h s1 msg
    let s2 ← lift (Array.to_slice a)
    let w ← wipe.cut 64#usize s2 0#usize
    ok (core.result.Result.Ok w)

/-- [all_live::group::LOW]
    Source: 'all-live/src/group.rs' -/
@[global_simps, irreducible]
def _root_.all_live.group.LOW : Result Std.Usize := 416#usize * params.K

/-- [all_live::group::KEY]
    Source: 'all-live/src/group.rs' -/
@[global_simps, irreducible] def _root_.all_live.group.KEY : Std.Usize := 1952#usize

/-- [all_live::group::HEAD]
    Source: 'all-live/src/group.rs' -/
@[global_simps, irreducible]
def _root_.all_live.group.HEAD : Result Std.Usize := do
  let i ← 3#usize + group.KEY
  let i1 ← group.LOW
  i + i1

/-- [all_live::group::low_part]: loop body 1:
    Source: 'all-live/src/group.rs' -/
@[rust_loop_body]
def _root_.all_live.group.low_part_loop0_loop0.body
  (high : Array Std.U32 256#usize) (low : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let i1 ← Array.index_usize high i
    let i2 ← i1 <<< 13#i32
    let i3 ← Array.index_usize low i
    let i4 ← mldsa.ring.add i2 i3
    let a ← Array.update t i i4
    ok (cont (iter1, a))

/-- [all_live::group::low_part]: loop 1:
    Source: 'all-live/src/group.rs' -/
@[rust_loop]
def _root_.all_live.group.low_part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.U32 256#usize)
  (low : Array Std.U32 256#usize) (t : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, t1) => group.low_part_loop0_loop0.body high low iter1 t1)
    (iter, t)

/-- [all_live::group::low_part]: loop body 0:
    Source: 'all-live/src/group.rs' -/
@[rust_loop_body]
def _root_.all_live.group.low_part_loop0.body
  (pk : Slice Std.U8) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some l =>
    let i ← 320#usize * l
    let i1 ← 32#usize + i
    let high ← mldsa.encode.unpack pk i1 10#u32
    let i2 ← 416#usize * l
    let low ← mldsa.encode.unpack_centred b i2 4096#u32 13#u32
    let t := Array.repeat 256#usize 0#u32
    let t1 ←
      group.low_part_loop0_loop0 { start := 0#usize, «end» := 256#usize } high
        low t
    let (_, a) ← mldsa.round.power2rounds t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) t0 l
    let t01 := index_mut_back a
    ok (cont (iter1, t01))

/-- [all_live::group::low_part]: loop 0:
    Source: 'all-live/src/group.rs' -/
@[rust_loop]
def _root_.all_live.group.low_part_loop0
  (iter : core.ops.range.Range Std.Usize) (pk : Slice Std.U8)
  (b : Slice Std.U8) (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, t01) => group.low_part_loop0.body pk b iter1 t01)
    (iter, t0)

/-- [all_live::group::low_part]:
    Source: 'all-live/src/group.rs' -/
def _root_.all_live.group.low_part
  (pk : Slice Std.U8) (b : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i32
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      params.K
  group.low_part_loop0 { start := 0#usize, «end» := params.K } pk b t0

/-- [all_live::group::{all_live::group::Group}::read]:
    Source: 'all-live/src/group.rs' -/
def _root_.all_live.group.Group.read
  (record : Slice Std.U8) : Result (core.result.Result group.Group Abort) := do
  let r ← pack.Reader.new
  let (r1, r2) ← pack.Reader.take r record 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← params.Row.named val
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some row =>
      let (r3, r4) ← pack.Reader.take r2 record group.KEY
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let pk ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
        let i ← group.LOW
        let (r5, r6) ← pack.Reader.take r4 record i
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i1 ← params.Row.parties row
          let i2 ← 32#usize * i1
          let (r7, r8) ← pack.Reader.take r6 record i2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let digests ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
            let r9 ← pack.Reader.done r8 record
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s := alloc.vec.Vec.deref pk
              let w ← wipe.cut 32#usize s 0#usize
              let a ← hash.matrix w
              let s1 := alloc.vec.Vec.deref pk
              let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
              let a1 ← hash.h s1 s2
              let s3 ← lift (Array.to_slice a1)
              let tr ← wipe.cut 64#usize s3 0#usize
              let s4 := alloc.vec.Vec.deref pk
              let o1 ←
                mldsa.verify.PublicKey.with_matrix mldsa.params.Set.MlDsa65 s4
                  a tr
              match o1 with
              | none => ok (core.result.Result.Err Abort.Malformed)
              | some key =>
                let s5 := alloc.vec.Vec.deref pk
                let v ← group.low_part s5 val2
                let s6 := alloc.vec.Vec.deref v
                let steer1 ← steer.table key.a s6
                let i3 ← 32#u64 * row.variance
                let nonce ←
                  gauss.Shape.new (i3, 1#u64) (row.variance, 1#u64) params.L
                    params.K
                let i4 ← accept.PAD_DRAW
                let pad ←
                  gauss.Shape.new (i4, 1#u64) (1#u64, 1#u64) params.L params.K
                let a2 ← hash.group record
                ok (core.result.Result.Ok
                  {
                    row,
                    gid := a2,
                    pk,
                    key,
                    digests,
                    steer := steer1,
                    nonce,
                    pad
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                group.Group (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              group.Group (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            group.Group (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          group.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [all_live::group::{all_live::group::Group}::public_key]:
    Source: 'all-live/src/group.rs' -/
def _root_.all_live.group.Group.public_key (self : group.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [all_live::group::{all_live::group::Group}::row]:
    Source: 'all-live/src/group.rs' -/
def _root_.all_live.group.Group.impl.row (self : group.Group) : Result params.Row := do
  ok self.row

end all_live
