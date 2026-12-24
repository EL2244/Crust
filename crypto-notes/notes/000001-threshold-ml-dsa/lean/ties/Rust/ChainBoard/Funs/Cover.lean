-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_prepared::posts::table_size]: loop body 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.posts.table_size_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : varve.setup.Plan) (k : varve.setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 48#usize)
  (a2 : Array Std.U8 48#usize) (v1 : alloc.vec.Vec Std.U16)
  (v2 : alloc.vec.Vec Std.U16) (v3 : alloc.vec.Vec Std.U16)
  (v4 : alloc.vec.Vec Std.U16) (a3 : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some u =>
    let i3 ←
      varve.table.Head.leaf_len
        {
          sid := a1,
          run := a2,
          dealers := v1,
          missing := v2,
          helpers := v3,
          coin := v4,
          capsules := a3
        }
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } u
    let i4 ← varve.field.packed_len i3
    let size1 ← size + i4
    ok (cont (iter1, size1))

/-- [chain_prepared::posts::table_size]: loop 0:
    Source: 'prepared/src/posts.rs' -/
@[rust_loop]
def _root_.chain_prepared.posts.table_size_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (p : varve.setup.Plan)
  (k : varve.setup.Keyring) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a1 : Array Std.U8 48#usize) (a2 : Array Std.U8 48#usize)
  (v1 : alloc.vec.Vec Std.U16) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (a3 : Array Std.U8 48#usize) (size : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, size1) => posts.table_size_loop.body a i i1 i2 p k v a1 a2 v1
      v2 v3 v4 a3 iter1 size1)
    (iter, size)

/-- [chain_prepared::posts::table_size]:
    Source: 'prepared/src/posts.rs' -/
def _root_.chain_prepared.posts.table_size
  (setup : varve.setup.Setup) (root : Array Std.U8 48#usize)
  (cover : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len cover
  if i < varve.wire.DIGEST
  then ok none
  else
    let i1 := Slice.len cover
    let i2 ← i1 - varve.wire.DIGEST
    let bytes1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) cover
        { «end» := i2 }
    let i3 := Slice.len cover
    let i4 ← i3 - varve.wire.DIGEST
    let top ← varve.wire.digest_at cover i4
    let o ← varve.table.Head.from_bytes setup bytes1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← varve.hash.root bytes1 top
      let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a root
      if b
      then ok none
      else
        let i5 := Slice.len bytes1
        let i6 := alloc.vec.Vec.len val.missing
        let i7 ← varve.wire.CAPSULE * i6
        let i8 := alloc.vec.Vec.len val.helpers
        let i9 ← i7 * i8
        let size ← i5 + i9
        let i10 ← varve.setup.Plan.rows setup.plan
        let i11 ← i10 + 1#usize
        let size1 ←
          posts.table_size_loop { start := 1#usize, «end» := i11 } setup.sid
            setup.n setup.f setup.t setup.plan setup.keys setup.encapsulation
            val.sid val.run val.dealers val.missing val.helpers val.coin
            val.capsules size
        ok (some size1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual

end chain_prepared
