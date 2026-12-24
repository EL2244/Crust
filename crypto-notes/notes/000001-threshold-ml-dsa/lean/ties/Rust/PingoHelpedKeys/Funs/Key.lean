-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedKeys.Types
import Rust.PingoHelpedKeys.Funs.AllocSrcAlloc
import Rust.PingoHelpedKeys.Funs.Nonce
import Rust.PingoHelpedKeys.Funs.Pieces
import Rust.PingoHelpedKeys.Funs.Rows
import Rust.PingoHelpedKeys.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::key::fraction_len]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.fraction_len (row : rows.Row) : Result Std.Usize := do
  if row.stock
  then ok 0#usize
  else pingo.key.FRACTION

/-- [glaze_helped::key::record_len]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.record_len (row : rows.Row) : Result Std.Usize := do
  let i ← key.fraction_len row
  let i1 ← 288#usize + i
  let i2 ← pingo.key.IMAGE
  i1 + i2

/-- [glaze_helped::key::public]: loop body 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.public_loop0_loop0.body
  (j : Std.Usize) (high : Array Std.U32 256#usize)
  (low : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some i =>
    let i1 ← Array.index_usize high i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t1 j
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a1 ← Array.update a i i2
    let i3 ← Array.index_usize low i
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t0 j
    let i4 ← lift (IScalar.cast .I64 i3)
    let a3 ← Array.update a2 i i4
    let v := index_mut_back1 a3
    let v1 := index_mut_back a1
    ok (cont (iter1, v1, v))

/-- [glaze_helped::key::public]: loop 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.public_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (j : Std.Usize)
  (high : Array Std.U32 256#usize) (low : Array Std.I32 256#usize) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => key.public_loop0_loop0.body j high low iter1 t11
      t01)
    (iter, t1, t0)

/-- [glaze_helped::key::public]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.public_loop0.body
  (t : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some j =>
    let a ← Slice.index_usize t j
    let (high, low) ← mldsa.round.power2rounds a
    let (t11, t01) ←
      key.public_loop0_loop0 { start := 0#usize, «end» := 256#usize } t1 t0 j
        high low
    ok (cont (iter1, t11, t01))

/-- [glaze_helped::key::public]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.public_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => key.public_loop0.body t iter1 t11 t01)
    (iter, t1, t0)

/-- [glaze_helped::key::public]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.public
  (rho : Array Std.U8 32#usize) (t : Slice (Array Std.U32 256#usize)) :
  Result glaze.fips.Public
  := do
  let a := Array.repeat 256#usize 0#i64
  let i ← pingo.params.K
  let t1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let a1 := Array.repeat 256#usize 0#i64
  let i1 ← pingo.params.K
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 i1
  let i2 ← pingo.params.K
  let (t11, t01) ← key.public_loop0 { start := 0#usize, «end» := i2 } t t1 t0
  let s := alloc.vec.Vec.deref t11
  let s1 := alloc.vec.Vec.deref t01
  glaze.fips.Public.from_parts pingo.params.FORMAT rho s s1

/-- [glaze_helped::key::fraction_count]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.fraction_count (row : rows.Row) : Result Std.Usize := do
  if row.stock
  then ok 0#usize
  else pingo.ramp.SIZE

/-- [glaze_helped::key::fraction]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.fraction_loop.body
  (step : Std.U32) (steps : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) steps
        c
    let i1 ← mldsa.ring.mul i step
    let i2 ← c / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i2
    let i3 ← c % 256#usize
    let a1 ← Array.update a i3 i1
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze_helped::key::fraction]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.fraction_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (step : Std.U32)
  (steps : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => key.fraction_loop.body step steps iter1 out1)
    (iter, out)

/-- [glaze_helped::key::fraction]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.fraction
  (row : rows.Row) (bytes : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U32 256#usize))
    pingo.Abort)
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← pingo.params.L
  let i1 ← pingo.params.K
  let i2 ← i + i1
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i2
  let i3 ← 1#u32 <<< pingo.ramp.GRID
  let step ← pingo.key.inverse i3
  let i4 ← key.fraction_count row
  let r ← pingo.wire.unpack bytes pingo.ramp.GRID i4
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i5 := alloc.vec.Vec.len val
    let out1 ← key.fraction_loop { start := 0#usize, «end» := i5 } out step val
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U32 256#usize)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::key::engine]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.engine
  (plan : rows.Plan) (d : pingo.params.Derived) :
  Result pingo.params.Derived
  := do
  let b ← rows.Plan.named plan
  if b
  then
    let r ← rows.Plan.impl.row plan
    ok { d with row := { d.row with t := r.base.active } }
  else ok d

/-- [glaze_helped::key::{glaze_helped::key::Group}::read]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Group.read
  (plan : rows.Plan) (did : Array Std.U8 64#usize) (record : Slice Std.U8) :
  Result (core.result.Result key.Group pingo.Abort)
  := do
  let row ← rows.Plan.impl.row plan
  let r ← pingo.wire.Reader.new record
  let (r1, r2) ← pingo.wire.Reader.array 64#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pingo.wire.Reader.array 64#usize r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pingo.wire.Reader.take r4 64#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r7, r8) ← pingo.wire.Reader.array 64#usize r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r9, r10) ← pingo.wire.Reader.array 32#usize r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let i ← key.fraction_len row
            let (r11, r12) ← pingo.wire.Reader.take r10 i
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let r13 ← key.fraction row val4
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let i1 ← pingo.key.IMAGE
                let (r14, r15) ← pingo.wire.Reader.take r12 i1
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  let r16 ← pingo.key.image val6
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r16
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val7 =>
                    let r17 ← pingo.wire.Reader.done r15
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r17
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let b ←
                        core.array.equality.PartialEqArray.ne
                          core.cmp.PartialEqU8 val did
                      if b
                      then ok (core.result.Result.Err pingo.Abort.Refused)
                      else
                        let s := alloc.vec.Vec.deref val7
                        let «public» ← key.public val3 s
                        let d ← pingo.params.derive row.base
                        let engine ← key.engine plan d
                        let p ← rows.Plan.Insts.CoreCloneClone.clone plan
                        let a ← pingo.key.kid record
                        let t ← pingo.steer.Table.new «public» row.base.dev2
                        let s1 ← nonce.Samplers.of row
                        let l ← pieces.Laws.new row
                        ok (core.result.Result.Ok
                          {
                            plan := p,
                            d,
                            kid := a,
                            «public»,
                            fraction := val5,
                            steering := t,
                            sid := val1,
                            salt := val2,
                            did := val,
                            engine,
                            samplers := s1,
                            laws := l
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        key.Group (core.convert.FromSame pingo.Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.Group (core.convert.FromSame pingo.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.Group (core.convert.FromSame pingo.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.Group (core.convert.FromSame pingo.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Group (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Group (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Group (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Group (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Group (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::{impl core::ops::drop::Drop for glaze_helped::key::Turn}::drop]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Turn.Insts.CoreOpsDropDrop.drop
  (self : key.Turn) : Result key.Turn := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.share
  ok { self with share := v }

/-- Trait implementation: [glaze_helped::key::{impl core::ops::drop::Drop for glaze_helped::key::Turn}]
    Source: 'glaze/helped/src/key.rs' -/
@[reducible]
def _root_.glaze_helped.key.Turn.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Turn := {
  drop := key.Turn.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new::{impl core::ops::function::FnOnce<(glaze::key::KeyCheck,), pingo::Abort> for glaze_helped::key::{glaze_helped::key::Turn}::new::{closure}}::call_once]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort.call_once
  (c : key.Turn.new.closure) (tupled_args : glaze.key.KeyCheck) :
  Result pingo.Abort
  := do
  ok pingo.Abort.Own

/-- Trait implementation: [glaze_helped::key::{glaze_helped::key::Turn}::new::{impl core::ops::function::FnOnce<(glaze::key::KeyCheck,), pingo::Abort> for glaze_helped::key::{glaze_helped::key::Turn}::new::{closure}}]
    Source: 'glaze/helped/src/key.rs' -/
@[reducible]
def _root_.glaze_helped.key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort :
  core.ops.function.FnOnce key.Turn.new.closure glaze.key.KeyCheck pingo.Abort
  := {
  call_once :=
    key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort.call_once
}

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new]: loop body 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Turn.new_loop0_loop0.body
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← Slice.index_usize share j
    let i1 ← Array.index_usize a i
    let i2 ← mldsa.ring.reduce_signed i1
    let i3 ← mldsa.ring.mul i2 inverse
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v j
    let a2 ← Array.update a1 i i3
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new]: loop 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Turn.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => key.Turn.new_loop0_loop0.body share inverse j iter1 v1)
    (iter, v)

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Turn.new_loop0.body
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let v1 ←
      key.Turn.new_loop0_loop0 { start := 0#usize, «end» := 256#usize } share
        inverse v j
    ok (cont (iter1, v1))

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Turn.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => key.Turn.new_loop0.body share inverse iter1 v1)
    (iter, v)

/-- [glaze_helped::key::{glaze_helped::key::Turn}::new]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Turn.new
  (g : key.Group) (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (core.result.Result key.Turn pingo.Abort)
  := do
  let r ← rows.Plan.impl.row g.plan
  let scale ← rows.Row.scale r
  let i ← lift (IScalar.hcast .U32 scale)
  let inverse ← pingo.key.inverse i
  let r1 ← rows.Plan.impl.row g.plan
  let d ← rows.Row.shaping r1
  let r2 ← pingo.shape.shape d rest scale
  let r3 ←
    core.result.Result.map_err
      key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort r2 ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 256#usize 0#u32
    let i1 ← pingo.params.L
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
        a i1
    let i2 ← pingo.params.L
    let v1 ←
      key.Turn.new_loop0 { start := 0#usize, «end» := i2 } share inverse v
    ok (core.result.Result.Ok { share := v1, shape := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Turn (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::{impl core::ops::drop::Drop for glaze_helped::key::Key}::drop]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.Insts.CoreOpsDropDrop.drop (self : key.Key) : Result key.Key := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.links
  ok { self with pairs := v, links := v1 }

/-- Trait implementation: [glaze_helped::key::{impl core::ops::drop::Drop for glaze_helped::key::Key}]
    Source: 'glaze/helped/src/key.rs' -/
@[reducible]
def _root_.glaze_helped.key.Key.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Key := {
  drop := key.Key.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_helped::key::{glaze_helped::key::Key}::group]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.impl.group
  (self : key.Key) : Result (alloc.sync.Arc key.Group) := do
  ok self.group

/-- [glaze_helped::key::{glaze_helped::key::Key}::set]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.impl.set (self : key.Key) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.set)

/-- [glaze_helped::key::{glaze_helped::key::Key}::active]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.impl.active (self : key.Key) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.active)

/-- [glaze_helped::key::{glaze_helped::key::Key}::order]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.impl.order (self : key.Key) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.order)

/-- [glaze_helped::key::{glaze_helped::key::Key}::place]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.impl.place (self : key.Key) : Result Std.Usize := do
  ok self.place

/-- [glaze_helped::key::{impl core::ops::drop::Drop for glaze_helped::key::Store}::drop]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.Insts.CoreOpsDropDrop.drop
  (self : key.Store) : Result key.Store := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seeds
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.links
  ok { self with seeds := v, links := v1 }

/-- Trait implementation: [glaze_helped::key::{impl core::ops::drop::Drop for glaze_helped::key::Store}]
    Source: 'glaze/helped/src/key.rs' -/
@[reducible]
def _root_.glaze_helped.key.Store.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Store := {
  drop := key.Store.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_helped::key::seed_of]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.seed_of
  (kid : Array Std.U8 64#usize) (group : Std.U64)
  (root : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 105#u8, 103#u8, 109#u8, 97#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice kid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U64.to_le_bytes group)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice root)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest32 x3

/-- [glaze_helped::key::spread]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.spread_loop.body
  (seed : Slice Std.U8) (inside : Std.U32) (me : Std.Usize) (want : Std.U32)
  (index : Slice Std.U32) (groups : Slice mldsa.keccak.Xof) (some1 : Std.U32) :
  Result (ControlFlow ((Slice mldsa.keccak.Xof) × Std.U32) (Slice
    mldsa.keccak.Xof))
  := do
  if some1 != 0#u32
  then
    let i ← core.num.U32.count_ones some1
    let groups1 ←
      if i = want
      then
        do
        let i1 ← 1#u32 <<< me
        let i2 ← lift (some1 ||| i1)
        let i3 ← lift (UScalar.cast .Usize i2)
        let i4 ← Slice.index_usize index i3
        let i5 ← lift (UScalar.cast .Usize i4)
        let (x, index_mut_back) ← Slice.index_mut_usize groups i5
        let x1 ← mldsa.keccak.Xof.absorb x seed
        ok (index_mut_back x1)
      else ok groups
    let i1 ← some1 - 1#u32
    let some2 ← lift (i1 &&& inside)
    ok (cont (groups1, some2))
  else ok (done groups)

/-- [glaze_helped::key::spread]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.spread_loop
  (seed : Slice Std.U8) (inside : Std.U32) (me : Std.Usize) (want : Std.U32)
  (index : Slice Std.U32) (groups : Slice mldsa.keccak.Xof) (some1 : Std.U32) :
  Result (Slice mldsa.keccak.Xof)
  := do
  loop
    (fun (groups1, some2) => key.spread_loop.body seed inside me want index
      groups1 some2)
    (groups, some1)

/-- [glaze_helped::key::spread]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.spread
  (seed : Slice Std.U8) (inside : Std.U32) (me : Std.Usize) (want : Std.U32)
  (index : Slice Std.U32) (groups : Slice mldsa.keccak.Xof) :
  Result (Slice mldsa.keccak.Xof)
  := do
  let i ← core.num.U32.count_ones inside
  let some1 ← if i >= want
              then ok inside
              else ok 0#u32
  key.spread_loop seed inside me want index groups some1

/-- [glaze_helped::key::{glaze_helped::key::Store}::new]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.new_loop0.body
  (party : Std.Usize) (all : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (val : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all m
    let i1 ← i >>> party
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all
          m
      let val1 ← alloc.vec.Vec.push val i3
      ok (cont (iter1, val1))
    else ok (cont (iter1, val))

/-- [glaze_helped::key::{glaze_helped::key::Store}::new]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.new_loop0
  (iter : core.ops.range.Range Std.Usize) (party : Std.Usize)
  (val : alloc.vec.Vec Std.U64) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, val1) => key.Store.new_loop0.body party all iter1 val1)
    (iter, val)

/-- [glaze_helped::key::{glaze_helped::key::Store}::new]: loop body 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.new_loop1.body
  (party : Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some j =>
    let i ← 1#u64 <<< party
    let i1 ← 1#u64 <<< j
    let pair ← lift (i ||| i1)
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref v1
    let root ← pieces.root g.sid pair s s1
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let a2 ← key.seed_of g1.kid pair a1
    let v3 ← alloc.vec.Vec.push v2 a2
    ok (cont (iter1, v3))

/-- [glaze_helped::key::{glaze_helped::key::Store}::new]: loop 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.new_loop1
  (iter : core.ops.range.Range Std.Usize) (party : Std.Usize)
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v3) => key.Store.new_loop1.body party a v v1 iter1 v3)
    (iter, v2)

/-- [glaze_helped::key::{glaze_helped::key::Store}::new]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.new
  (group : alloc.sync.Arc key.Group) (party : Std.Usize)
  (seeds : alloc.vec.Vec Std.U8) :
  Result (core.result.Result key.Store pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) g.d.row.n
  if party >= g.d.row.n
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
    let r ← rows.Plan.seeded g1.plan
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
      let i ← rows.Plan.held g2.plan
      let r1 ← pingo.memory.space Std.U64 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i1 := alloc.vec.Vec.len val
        let v1 ←
          key.Store.new_loop0 { start := 0#usize, «end» := i1 } party val1 val
        let i2 := alloc.vec.Vec.len seeds
        let i3 := alloc.vec.Vec.len v1
        let i4 ← 32#usize * i3
        if i2 != i4
        then ok (core.result.Result.Err pingo.Abort.Malformed)
        else
          let g3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
          let s := alloc.vec.Vec.deref v1
          let r2 ← rows.Plan.covered g3.plan s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            if val2
            then
              let v2 ←
                key.Store.new_loop1 { start := 0#usize, «end» := g.d.row.n }
                  party group v1 seeds v
              ok (core.result.Result.Ok
                { group, party, held := v1, seeds, links := v2 })
            else ok (core.result.Result.Err pingo.Abort.Refused)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Store (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Store (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Store (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::{glaze_helped::key::Store}::group]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.impl.group
  (self : key.Store) : Result (alloc.sync.Arc key.Group) := do
  ok self.group

/-- [glaze_helped::key::{glaze_helped::key::Store}::party]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.impl.party (self : key.Store) : Result Std.Usize := do
  ok self.party

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.set_seeds_loop0.body
  (order : Slice Std.Usize) (g : alloc.sync.Arc key.Group)
  (sets : alloc.vec.Vec Std.U32) (all : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (index : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec mldsa.keccak.Xof)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec mldsa.keccak.Xof)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (index, groups))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        a
    let i1 ← lift (all ^^^ i)
    let i2 ← lift (UScalar.cast .Usize i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        index i2
    let i3 ← lift (UScalar.cast .U32 a)
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        a
    let i5 ← pingo.seeds.group order i4
    let x ← pingo.ramp.root g1.sid i5
    let groups1 ← alloc.vec.Vec.push groups x
    let index1 := index_mut_back i3
    ok (cont (iter1, index1, groups1))

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.set_seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.Usize)
  (g : alloc.sync.Arc key.Group) (sets : alloc.vec.Vec Std.U32) (all : Std.U32)
  (index : alloc.vec.Vec Std.U32) (groups : alloc.vec.Vec mldsa.keccak.Xof) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  loop
    (fun (iter1, index1, groups1) => key.Store.set_seeds_loop0.body order g
      sets all iter1 index1 groups1)
    (iter, index, groups)

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop body 2:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.set_seeds_loop1_loop0.body
  (v : alloc.vec.Vec Std.U64) (order : Slice Std.Usize) (me : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (inside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inside)
  | some p =>
    let b : Bool ←
      if p != me
      then
        do
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
            m
        let i1 ← Slice.index_usize order p
        let i2 ← i >>> i1
        let i3 ← lift (i2 &&& 1#u64)
        ok (i3 = 1#u64)
      else ok false
    let i ← lift (core.convert.num.FromU32Bool.from b)
    let i1 ← i <<< p
    let inside1 ← lift (inside ||| i1)
    ok (cont (iter1, inside1))

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop 2:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.set_seeds_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (order : Slice Std.Usize) (me : Std.Usize) (m : Std.Usize) (inside : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, inside1) => key.Store.set_seeds_loop1_loop0.body v order me m
      iter1 inside1)
    (iter, inside)

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop body 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.set_seeds_loop1.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (order : Slice Std.Usize) (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (index : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (groups : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done groups)
  | some m =>
    let inside ←
      key.Store.set_seeds_loop1_loop0 { start := 0#usize, «end» := i } v order
        me m 0#u32
    let i2 ← 32#usize * m
    let i3 ← 32#usize * m
    let i4 ← i3 + 32#usize
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i2, «end» := i4 }
    let i5 ← i - i1
    let i6 ← i5 - 1#usize
    let i7 ← lift (UScalar.cast .U32 i6)
    let s := alloc.vec.Vec.deref index
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut groups)
    let s2 ← key.spread seed inside me i7 s s1
    let groups1 := deref_mut_back s2
    ok (cont (iter1, groups1))

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.set_seeds_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U8) (order : Slice Std.Usize) (me : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (index : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, groups1) => key.Store.set_seeds_loop1.body v v1 order me i i1
      index iter1 groups1)
    (iter, groups)

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop body 3:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.set_seeds_loop2.body
  (order : Slice Std.Usize) (g : alloc.sync.Arc key.Group)
  (sets : alloc.vec.Vec Std.U32) (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Xof) groups a
    let x1 ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x
    let a1 ← mldsa.keccak.Xof.digest64 x1
    let root ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        a
    let i1 ← pingo.seeds.group order i
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let a3 ← key.seed_of g1.kid i1 a2
    let out1 ← alloc.vec.Vec.push out a3
    ok (cont (iter1, out1))

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]: loop 3:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.set_seeds_loop2
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.Usize)
  (g : alloc.sync.Arc key.Group) (sets : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => key.Store.set_seeds_loop2.body order g sets groups
      iter1 out1)
    (iter, out)

/-- [glaze_helped::key::{glaze_helped::key::Store}::set_seeds]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.set_seeds
  (self : key.Store) (order : Slice Std.Usize) (me : Std.Usize) :
  Result (core.result.Result pingo.seeds.Seeds pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let sets ← pingo.seeds.sets g.d.row.t g.d.row.f me
  let i ← 1#u32 <<< g.d.row.t
  let all ← i - 1#u32
  let i1 ← 1#usize <<< g.d.row.t
  let r ← pingo.memory.zeros core.clone.CloneU32 i1 0#u32
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := alloc.vec.Vec.len sets
    let r1 ← pingo.memory.space mldsa.keccak.Xof i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i3 := alloc.vec.Vec.len sets
      let (index, groups) ←
        key.Store.set_seeds_loop0 { start := 0#usize, «end» := i3 } order
          self.group sets all val val1
      let i4 := alloc.vec.Vec.len self.held
      let groups1 ←
        key.Store.set_seeds_loop1 { start := 0#usize, «end» := i4 } self.held
          self.seeds order me g.d.row.t g.d.row.f index groups
      let i5 := alloc.vec.Vec.len groups1
      let r2 ← pingo.memory.space (Array Std.U8 32#usize) i5
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i6 := alloc.vec.Vec.len sets
        let out ←
          key.Store.set_seeds_loop2 { start := 0#usize, «end» := i6 } order
            self.group sets groups1 val2
        let o ← pingo.seeds.Seeds.new order g.d.row.f me out
        core.option.Option.ok_or o pingo.Abort.Refused
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pingo.seeds.Seeds (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pingo.seeds.Seeds (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pingo.seeds.Seeds (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::{glaze_helped::key::Store}::turns_of]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.turns_of_loop0.body
  (order : Slice Std.Usize) (me : Std.Usize) (g : alloc.sync.Arc key.Group)
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some turn =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let o1 ← key.Group.slot g1 turn me
    let b := core.option.Option.is_some o1
    if b
    then
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
      let v ← key.Group.actives g2 turn
      let s := alloc.vec.Vec.deref v
      let i ← names.group order s
      let sets1 ← alloc.vec.Vec.push sets i
      ok (cont (iter1, sets1))
    else ok (cont (iter1, sets))

/-- [glaze_helped::key::{glaze_helped::key::Store}::turns_of]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.turns_of_loop0
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.Usize)
  (me : Std.Usize) (g : alloc.sync.Arc key.Group)
  (sets : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sets1) => key.Store.turns_of_loop0.body order me g iter1
      sets1)
    (iter, sets)

/-- [glaze_helped::key::{glaze_helped::key::Store}::turns_of]: loop body 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.turns_of_loop1.body
  (me : Std.Usize) (g : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (iter : core.ops.range.Range Std.Usize)
  (turns : alloc.vec.Vec (Option key.Turn)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option key.Turn)) × Std.Usize) (core.result.Result (alloc.vec.Vec (Option
    key.Turn)) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok turns))
  | some turn =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let o1 ← key.Group.slot g1 turn me
    let b := core.option.Option.is_some o1
    if b
    then
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
      let z ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
          (alloc.vec.Vec (Array Std.I64 256#usize))))) v next
      let (v1, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))) z
      let s := alloc.vec.Vec.deref v1
      let z1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
          (alloc.vec.Vec (Array Std.I64 256#usize))))) v next
      let (_, v2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))) z1
      let s1 := alloc.vec.Vec.deref v2
      let r ← key.Turn.new g2 s s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let turns1 ← alloc.vec.Vec.push turns (some val)
        let next1 ← next + 1#usize
        ok (cont (iter1, turns1, next1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Option key.Turn)) (core.convert.FromSame
            pingo.Abort) residual
        ok (done r1)
    else
      let turns1 ← alloc.vec.Vec.push turns none
      ok (cont (iter1, turns1, next))

/-- [glaze_helped::key::{glaze_helped::key::Store}::turns_of]: loop 1:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.turns_of_loop1
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (g : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  (turns : alloc.vec.Vec (Option key.Turn)) (next : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Option key.Turn)) pingo.Abort)
  := do
  loop
    (fun (iter1, turns1, next1) => key.Store.turns_of_loop1.body me g v iter1
      turns1 next1)
    (iter, turns, next)

/-- [glaze_helped::key::{glaze_helped::key::Store}::turns_of]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.turns_of
  (self : key.Store) (order : Slice Std.Usize) (me : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Option key.Turn)) pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← rows.Plan.turns g.plan
  let sets ←
    key.Store.turns_of_loop0 { start := 0#usize, «end» := i } order me
      self.group (alloc.vec.Vec.new Std.U64)
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let s := alloc.vec.Vec.deref self.held
  let s1 := alloc.vec.Vec.deref self.seeds
  let g3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let g4 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let s2 := alloc.vec.Vec.deref sets
  let r ←
    pieces.Laws.draw g3.laws g4.plan
      { sid := g1.sid, salt := g2.salt, groups := s, seeds := s1 } self.party
      s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.good
    then
      let g5 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let i1 ← rows.Plan.turns g5.plan
      let turns := alloc.vec.Vec.with_capacity (Option key.Turn) i1
      let g6 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let i2 ← rows.Plan.turns g6.plan
      key.Store.turns_of_loop1 { start := 0#usize, «end» := i2 } me self.group
        val.shares turns 0#usize
    else ok (core.result.Result.Err pingo.Abort.Own)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option key.Turn)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_helped::key::{glaze_helped::key::Store}::key]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.key_loop.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (order : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        order p
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let pairs1 ← alloc.vec.Vec.push pairs a
    ok (cont (iter1, pairs1))

/-- [glaze_helped::key::{glaze_helped::key::Store}::key]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.key_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (order : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, pairs1) => key.Store.key_loop.body v order iter1 pairs1)
    (iter, pairs)

/-- [glaze_helped::key::{glaze_helped::key::Store}::key]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.key
  (self : key.Store) (set : Slice Std.Usize) (active : Slice Std.Usize) :
  Result (core.result.Result key.Key pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let r ← key.Group.places g set active
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let o ← names.place s self.party
    let r1 ← core.option.Option.ok_or o pingo.Abort.Refused
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val
      let r2 ← key.Store.turns_of self s1 val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s2 := alloc.vec.Vec.deref val
        let r3 ← key.Store.set_seeds self s2 val1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i := alloc.vec.Vec.len val
          let pairs := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) i
          let i1 := alloc.vec.Vec.len val
          let pairs1 ←
            key.Store.key_loop { start := 0#usize, «end» := i1 } self.links val
              pairs
          let group ←
            alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.group
          let links ←
            alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
              core.clone.CloneU8) self.links
          let set1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
          let active1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize active
          ok (core.result.Result.Ok
            {
              group,
              set := set1,
              active := active1,
              order := val,
              place := val1,
              seeds := val3,
              pairs := pairs1,
              links,
              turns := val2
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Key (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Key (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Key (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Key (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::{glaze_helped::key::Store}::approve]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Store.approve_loop.body
  (self : key.Store) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (g : alloc.sync.Arc key.Group) (receivers : Std.U64)
  (mu : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← receivers >>> i
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v i
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
      let a1 ← names.approval a g1.kid mu self.party i
      let s ← lift (Array.to_slice a1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::key::{glaze_helped::key::Store}::approve]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Store.approve_loop
  (self : key.Store) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (g : alloc.sync.Arc key.Group)
  (receivers : Std.U64) (mu : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Store.approve_loop.body self v g receivers mu
      iter1 out1)
    (iter, out)

/-- [glaze_helped::key::{glaze_helped::key::Store}::approve]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Store.approve
  (self : key.Store) (request : Slice Std.U8) (approval : key.Outside) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new request
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) approval.did ()
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g.did ()
  let b ←
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1
  if b
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) approval.kid ()
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g1.kid ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s2 s3
    if b1
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      if approval.party != self.party
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
        let b2 ← rows.Plan.is_open g2.plan
        if b2
        then
          let g3 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
          let i ← rows.Plan.impl.forms g3.plan
          if i != 0#u8
          then ok (core.result.Result.Err pingo.Abort.Refused)
          else
            let (r1, r2) ← names.read_group r
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let r3 ← pingo.wire.Reader.done r2
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                if val = 0#u64
                then ok (core.result.Result.Err pingo.Abort.Refused)
                else
                  let g4 ←
                    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                      self.group
                  let i1 ← rows.Plan.all g4.plan
                  let i2 ← lift (~~~ i1)
                  let i3 ← lift (val &&& i2)
                  if i3 != 0#u64
                  then ok (core.result.Result.Err pingo.Abort.Refused)
                  else
                    let i4 ← val >>> self.party
                    let i5 ← lift (i4 &&& 1#u64)
                    if i5 = 1#u64
                    then ok (core.result.Result.Err pingo.Abort.Refused)
                    else
                      let g5 ←
                        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                          self.group
                      let s4 := alloc.vec.Vec.deref approval.ctx
                      let s5 := alloc.vec.Vec.deref approval.message
                      let o ← mldsa.hash.mu g5.public.tr s4 s5
                      let r4 ← core.option.Option.ok_or o pingo.Abort.Refused
                      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
                      match cf2 with
                      | core.ops.control_flow.ControlFlow.Continue val1 =>
                        let i6 ← core.num.U64.count_ones val
                        let i7 ← lift (UScalar.cast .Usize i6)
                        let i8 ← 32#usize * i7
                        let out := alloc.vec.Vec.with_capacity Std.U8 i8
                        let g6 ←
                          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                            self.group
                        let out1 ←
                          key.Store.approve_loop self
                            { start := 0#usize, «end» := g6.d.row.n }
                            self.links self.group val val1 out
                        ok (core.result.Result.Ok out1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          pingo.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
        else ok (core.result.Result.Err pingo.Abort.Refused)

end glaze_helped
