-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Describe
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::confirm::HEAD]
    Source: 'rime/src/confirm.rs' -/
@[global_simps, irreducible]
def _root_.rime.confirm.HEAD : Array Std.U8 11#usize :=
  Array.make 11#usize [
    114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 114#u8, 101#u8, 99#u8, 111#u8,
    114#u8, 100#u8
    ]

/-- [rime::confirm::{rime::session::Signer}::acknowledge]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.Signer.acknowledge
  (self : session.Signer) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a := self.seed
  let s ← lift (Array.to_slice (Array.make 3#usize [ 97#u8, 99#u8, 107#u8 ]))
  let s1 ← lift (Array.to_slice self.g.gid)
  describe.identity_sign a s s1 fresh

/-- [rime::confirm::acknowledged]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.acknowledged
  (c : group.Checked) (acks : Slice Std.U8) (j : Std.U16) : Result Bool := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let «at» ← params.SIGNATURE * i1
  let s ← describe.Description.key c.description j
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ 97#u8, 99#u8, 107#u8 ]))
  let s2 ← lift (Array.to_slice c.g.gid)
  let i2 ← «at» + params.SIGNATURE
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) acks { start := «at», «end» := i2 }
  describe.identity_verify s s1 s2 s3

/-- [rime::confirm::first_failed]: loop body 0:
    Source: 'rime/src/confirm.rs' -/
@[rust_loop_body]
def _root_.rime.confirm.first_failed_loop.body
  (c : group.Checked) (acks : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done failed)
  | some j =>
    if failed = 0#u16
    then
      let b ← confirm.acknowledged c acks j
      if b
      then ok (cont (iter1, failed))
      else ok (cont (iter1, j))
    else ok (cont (iter1, failed))

/-- [rime::confirm::first_failed]: loop 0:
    Source: 'rime/src/confirm.rs' -/
@[rust_loop]
def _root_.rime.confirm.first_failed_loop
  (iter : core.ops.range.Range Std.U16) (c : group.Checked)
  (acks : Slice Std.U8) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => confirm.first_failed_loop.body c acks iter1
      failed1)
    (iter, failed)

/-- [rime::confirm::first_failed]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.first_failed
  (c : group.Checked) (acks : Slice Std.U8) (n : Std.U16) :
  Result Std.U16
  := do
  let i ← n + 1#u16
  confirm.first_failed_loop { start := 1#u16, «end» := i } c acks 0#u16

/-- [rime::confirm::test]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.test
  (c : group.Checked) (acks : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len acks
  let i1 ← lift (core.convert.num.FromUsizeU16.from c.g.row.n)
  let i2 ← params.SIGNATURE * i1
  if i != i2
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let failed ← confirm.first_failed c acks c.g.row.n
    if failed = 0#u16
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::confirm::first_odd]: loop body 0:
    Source: 'rime/src/confirm.rs' -/
@[rust_loop_body]
def _root_.rime.confirm.first_odd_loop.body
  (acks : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (odd : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done odd)
  | some m =>
    if odd = 0#u16
    then
      let v ← Slice.index_usize acks m
      let i := alloc.vec.Vec.len v
      if i != params.SIGNATURE
      then
        let i1 ← lift (UScalar.cast .U16 m)
        let odd1 ← i1 + 1#u16
        ok (cont (iter1, odd1))
      else ok (cont (iter1, odd))
    else ok (cont (iter1, odd))

/-- [rime::confirm::first_odd]: loop 0:
    Source: 'rime/src/confirm.rs' -/
@[rust_loop]
def _root_.rime.confirm.first_odd_loop
  (iter : core.ops.range.Range Std.Usize) (acks : Slice (alloc.vec.Vec Std.U8))
  (odd : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, odd1) => confirm.first_odd_loop.body acks iter1 odd1)
    (iter, odd)

/-- [rime::confirm::first_odd]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.first_odd
  (acks : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len acks
  confirm.first_odd_loop { start := 0#usize, «end» := i } acks 0#u16

/-- [rime::confirm::joined]: loop body 0:
    Source: 'rime/src/confirm.rs' -/
@[rust_loop_body]
def _root_.rime.confirm.joined_loop.body
  (acks : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize acks m
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::confirm::joined]: loop 0:
    Source: 'rime/src/confirm.rs' -/
@[rust_loop]
def _root_.rime.confirm.joined_loop
  (iter : core.ops.range.Range Std.Usize) (acks : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => confirm.joined_loop.body acks iter1 out1)
    (iter, out)

/-- [rime::confirm::joined]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.joined
  (acks : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len acks
  confirm.joined_loop { start := 0#usize, «end» := i } acks (alloc.vec.Vec.new
    Std.U8)

/-- [rime::confirm::confirm]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.confirm
  (description : Slice Std.U8) (data : Slice Std.U8)
  (acks : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← group.check_for description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len acks
    let i1 ← lift (core.convert.num.FromUsizeU16.from val.g.row.n)
    if i != i1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let odd ← confirm.first_odd acks
      if odd != 0#u16
      then ok (core.result.Result.Err Abort.Nobody)
      else
        let all ← confirm.joined acks
        let s := alloc.vec.Vec.deref all
        let r1 ← confirm.test val s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s1 ← lift (Array.to_slice confirm.HEAD)
          let i2 := Slice.len data
          let i3 ← lift (UScalar.cast .U32 i2)
          let a ← lift (core.num.U32.to_le_bytes i3)
          let s2 ← lift (Array.to_slice a)
          let v ← pack.join s1 s2
          let s3 := alloc.vec.Vec.deref v
          let v1 ← pack.join s3 data
          let s4 := alloc.vec.Vec.deref v1
          let s5 := alloc.vec.Vec.deref all
          let v2 ← pack.join s4 s5
          ok (core.result.Result.Ok v2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::confirm::check_confirmed]:
    Source: 'rime/src/confirm.rs' -/
def _root_.rime.confirm.check_confirmed
  (description : Slice Std.U8) (confirmed : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 11#usize r confirmed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice val)
    let s1 ← lift (Array.to_slice confirm.HEAD)
    let b ← wipe.same s s1
    if b
    then
      let (r3, r4) ← pack.Reader.array 4#usize r2 confirmed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i ← lift (core.num.U32.from_le_bytes val1)
        let len ← lift (UScalar.cast .Usize i)
        let (r5, r6) ← pack.Reader.take r4 confirmed len
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s2 := alloc.vec.Vec.deref val2
          let r7 ← group.check_for description s2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r8, _) ← pack.Reader.rest r6 confirmed
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let s3 := alloc.vec.Vec.deref val4
              let r9 ← confirm.test val3 s3
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok val3.g)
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
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

end rime
