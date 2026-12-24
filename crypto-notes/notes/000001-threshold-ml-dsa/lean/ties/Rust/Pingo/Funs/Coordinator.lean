-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Field
import Rust.Pingo.Funs.Names
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::coordinator::add_parts]: loop body 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.pingo.coordinator.add_parts_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (keys : Slice field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader × (Slice
    field.Fe)) ((core.result.Result Unit Abort) × wire.Reader × (Slice
    field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, keys))
  | some m =>
    let f ← Slice.index_usize keys m
    let (r1, r2) ← wire.Reader.field r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f val
      let s ← Slice.update keys m f1
      ok (cont (iter1, r2, s))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r3, r2, keys))

/-- [pingo::coordinator::add_parts]: loop 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop]
def _root_.pingo.coordinator.add_parts_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (keys : Slice field.Fe) :
  Result ((core.result.Result Unit Abort) × wire.Reader × (Slice field.Fe))
  := do
  loop
    (fun (iter1, r1, keys1) => coordinator.add_parts_loop.body iter1 r1 keys1)
    (iter, r, keys)

/-- [pingo::coordinator::add_parts]:
    Source: 'glaze/shared/src/coordinator.rs' -/
def _root_.pingo.coordinator.add_parts
  (r : wire.Reader) (keys : Slice field.Fe) :
  Result ((core.result.Result Unit Abort) × wire.Reader × (Slice field.Fe))
  := do
  let i := Slice.len keys
  coordinator.add_parts_loop { start := 0#usize, «end» := i } r keys

/-- [pingo::coordinator::add_response]: loop body 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.pingo.coordinator.add_response_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) ((core.result.Result Unit Abort) × (Slice (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), z))
  | some x =>
    let i ← Slice.index_usize values x
    if i >= mldsa.ring.Q
    then ok (done (core.result.Result.Err Abort.Malformed, z))
    else
      let i1 ← x / 256#usize
      let i2 ← x % 256#usize
      let a ← Slice.index_usize z i1
      let i3 ← Array.index_usize a i2
      let i4 ← Slice.index_usize values x
      let i5 ← mldsa.ring.add i3 i4
      let i6 ← x / 256#usize
      let i7 ← x % 256#usize
      let (a1, index_mut_back) ← Slice.index_mut_usize z i6
      let a2 ← Array.update a1 i7 i5
      let s := index_mut_back a2
      ok (cont (iter1, s))

/-- [pingo::coordinator::add_response]: loop 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop]
def _root_.pingo.coordinator.add_response_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit Abort) × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => coordinator.add_response_loop.body values iter1 z1)
    (iter, z)

/-- [pingo::coordinator::add_response]:
    Source: 'glaze/shared/src/coordinator.rs' -/
def _root_.pingo.coordinator.add_response
  (values : Slice Std.U32) (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit Abort) × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len values
  coordinator.add_response_loop { start := 0#usize, «end» := i } values z

/-- [pingo::coordinator::add_reply]:
    Source: 'glaze/shared/src/coordinator.rs' -/
def _root_.pingo.coordinator.add_reply
  (reply : Slice Std.U8) (active : Bool) (keys : Slice field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit Abort) × (Slice field.Fe) × (Slice (Array
    Std.U32 256#usize)))
  := do
  let r ← wire.Reader.new reply
  let (r1, r2, keys1) ← coordinator.add_parts r keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if active
    then
      let i ← names.RESPONSE
      let (r3, r4) ← wire.Reader.take r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← 5#usize * 256#usize
        let r5 ← wire.unpack val 23#u32 i1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s := alloc.vec.Vec.deref val1
          let (r6, z1) ← coordinator.add_response s z
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r7 ← wire.Reader.done r4
            ok (r7, keys1, z1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r7, keys1, z1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r6, keys1, z)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r5, keys1, z)
    else let r3 ← wire.Reader.done r2
         ok (r3, keys1, z)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, keys1, z)

/-- [pingo::coordinator::add_replies]: loop body 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.pingo.coordinator.add_replies_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (turn : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (keys : Slice field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fe) ×
    (Slice (Array Std.U32 256#usize))) ((core.result.Result Unit Abort) ×
    (Slice field.Fe) × (Slice (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), keys, z))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let o1 ←
      names.slot
        {
          t := i,
          n := i1,
          f := i2,
          active := i3,
          dev1 := i4,
          dev2 := i5,
          b := i6,
          level := i7,
          chain := i8
        } turn p
    let b := core.option.Option.is_some o1
    let (r, keys1, z1) ← coordinator.add_reply s b keys z
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, keys1, z1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, keys1, z1))

/-- [pingo::coordinator::add_replies]: loop 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop]
def _root_.pingo.coordinator.add_replies_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (turn : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit Abort) × (Slice field.Fe) × (Slice (Array
    Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, keys1, z1) => coordinator.add_replies_loop.body i i1 i2 i3 i4
      i5 i6 i7 i8 turn replies iter1 keys1 z1)
    (iter, keys, z)

/-- [pingo::coordinator::add_replies]:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[reducible]
def _root_.pingo.coordinator.add_replies
  (row : params.Row) (turn : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit Abort) × (Slice field.Fe) × (Slice (Array
    Std.U32 256#usize)))
  := do
  coordinator.add_replies_loop { start := 0#usize, «end» := row.t } row.t 
    row.n row.f row.active row.dev1 row.dev2 row.b row.level row.chain turn
    replies keys z

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::actives]:
    Source: 'glaze/shared/src/coordinator.rs' -/
def _root_.pingo.coordinator.Coordinator.actives
  (self : coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← params.Row.turns g1.d.row
  let i1 ← b % i
  params.Row.actives g.d.row i1

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]: loop body 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.pingo.coordinator.Coordinator.answered_loop0.body
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec field.Fe) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives m
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) keys
        m
    let s ← names.lock a i1 f
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (_, s2) ← names.shift s false s1
    let z1 := deref_mut_back s2
    ok (cont (iter1, z1))

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]: loop 0:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop]
def _root_.pingo.coordinator.Coordinator.answered_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (keys : alloc.vec.Vec field.Fe)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => coordinator.Coordinator.answered_loop0.body v a keys
      actives iter1 z1)
    (iter, z)

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]: loop body 2:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.pingo.coordinator.Coordinator.answered_loop1_loop0.body
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) sum l
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) z l
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i1 + i3
    let i5 ← core.num.I64.rem_euclid i4 params.Q
    let i6 ← lift (IScalar.hcast .U32 i5)
    let i7 ← mldsa.ring.centre i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) sum l
    let i8 ← lift (IScalar.cast .I64 i7)
    let a3 ← Array.update a2 i i8
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]: loop 2:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop]
def _root_.pingo.coordinator.Coordinator.answered_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => coordinator.Coordinator.answered_loop1_loop0.body z l
      iter1 sum1)
    (iter, sum)

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]: loop body 1:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.pingo.coordinator.Coordinator.answered_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let a2 ← mldsa.ring.multiply c a1
    let a3 ← mldsa.ring.sub_assign a a2
    let z1 := index_mut_back a3
    let sum1 ←
      coordinator.Coordinator.answered_loop1_loop0
        { start := 0#usize, «end» := 256#usize } z1 sum l
    ok (cont (iter1, z1, sum1))

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]: loop 1:
    Source: 'glaze/shared/src/coordinator.rs' -/
@[rust_loop]
def _root_.pingo.coordinator.Coordinator.answered_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, z1, sum1) => coordinator.Coordinator.answered_loop1.body v c
      iter1 z1 sum1)
    (iter, z, sum)

/-- [pingo::coordinator::{pingo::coordinator::Coordinator}::answered]:
    Source: 'glaze/shared/src/coordinator.rs' -/
def _root_.pingo.coordinator.Coordinator.answered
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  match s.call with
  | none => ok (core.result.Result.Err Abort.Refused)
  | some p =>
    let (pick, _) := p
    let i := Slice.len replies
    if i != g.d.row.t
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i1 ← g.d.row.f + 1#usize
      let keys ←
        alloc.vec.from_elem field.Fe.Insts.CoreCloneClone field.Fe.ZERO i1
      let a := Array.repeat 256#usize 0#u32
      let z ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU32) a 5#usize
      let i2 ← params.Row.turns g.d.row
      let i3 ← s.block.b % i2
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys)
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
      let (r, s3, s4) ← coordinator.add_replies g.d.row i3 replies s1 s2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let actives ← coordinator.Coordinator.actives self s.block.b
        let keys1 := deref_mut_back s3
        let i4 := alloc.vec.Vec.len keys1
        let z1 := deref_mut_back1 s4
        let z2 ←
          coordinator.Coordinator.answered_loop0
            { start := 0#usize, «end» := i4 } self.set s.view keys1 z1 actives
        let s5 ← lift (Array.to_slice pick.c_tilde)
        let (c, _) ← names.challenge s5
        let sum ← glaze.steer.offset params.FORMAT pick
        let sum1 ←
          coordinator.Coordinator.answered_loop1
            { start := 0#usize, «end» := 5#usize } g.fraction z2 c sum
        let s6 ← lift (Array.to_slice pick.c_tilde)
        let s7 := alloc.vec.Vec.deref sum1
        let s8 := alloc.vec.Vec.deref pick.w1
        let o ← glaze.fips.Public.finish g.public s6 s7 s8
        ok (core.result.Result.Ok o)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual

end pingo
