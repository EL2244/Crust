-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Convert
import Rust.MoulinUnaided.Funs.Load
import Rust.MoulinUnaided.Funs.Online
import Rust.MoulinUnaided.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::keygen::program::dealing_weights]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.dealing_weights
  (toss : moulin_mpc.toss.Coin) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) moulin_mpc.error.Abort)
  := do
  let s ← moulin_mpc.toss.Coin.stream toss 1#usize 0#usize
  let i ← placement.KEY_WITH_MACS
  let (r, _) ←
    moulin_mpc.hash.uniform moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
      i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← moulin_mpc.toss.Coin.stream toss 2#usize 0#usize
    let i1 ← placement.KEY_WITH_MACS
    let (r1, _) ←
      moulin_mpc.hash.uniform moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        s1 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 ← moulin_mpc.toss.Coin.stream toss 3#usize 0#usize
      let i2 ← placement.KEY_WITH_MACS
      let (r2, _) ←
        moulin_mpc.hash.uniform
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2 i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s3 ← moulin_mpc.toss.Coin.stream toss 4#usize 0#usize
        let i3 ← placement.KEY_WITH_MACS
        let (r3, _) ←
          moulin_mpc.hash.uniform
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3 i3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s4 ← moulin_mpc.toss.Coin.stream toss 5#usize 0#usize
          let i4 ← placement.KEY_WITH_MACS
          let (r4, _) ←
            moulin_mpc.hash.uniform
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s4 i4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let s5 ← moulin_mpc.toss.Coin.stream toss 6#usize 0#usize
            let i5 ← placement.KEY_WITH_MACS
            let (r5, _) ←
              moulin_mpc.hash.uniform
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5 i5
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let v ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
              let s6 := alloc.vec.Vec.deref v
              let v1 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s6
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val1
              let s7 := alloc.vec.Vec.deref v2
              let v3 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s7
              let v4 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val2
              let s8 := alloc.vec.Vec.deref v4
              let v5 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s8
              let v6 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val3
              let s9 := alloc.vec.Vec.deref v6
              let v7 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s9
              let v8 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val4
              let s10 := alloc.vec.Vec.deref v8
              let v9 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s10
              let v10 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val5
              let s11 := alloc.vec.Vec.deref v10
              let v11 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s11
              let y ←
                lift (Std.Array.to_slice
                  (Array.make 6#usize [ v1, v3, v5, v7, v9, v11 ] : Array
                  (alloc.vec.Vec moulin_core.field.Fp) 6#usize))
              let ret := alloc.slice.Slice.into_vec y
              ok (core.result.Result.Ok ret)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
                (core.convert.FromSame moulin_mpc.error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
              (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
            (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
          (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [moulin_unaided::keygen::program::open_dealing_sums]: loop body 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.open_dealing_sums_loop0_loop0.body
  (program : moulin_mpc.program.Program) (dealt : moulin_mpc.program.Wires)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Term)) (alloc.vec.Vec moulin_mpc.program.Term))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let w ← moulin_mpc.program.Program.at program dealt i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) weights l
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let t ← moulin_mpc.program.Wire.times w f
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [moulin_unaided::keygen::program::open_dealing_sums]: loop 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.open_dealing_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (dealt : moulin_mpc.program.Wires)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (l : Std.Usize) (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (alloc.vec.Vec moulin_mpc.program.Term)
  := do
  loop
    (fun (iter1, terms1) => keygen.program.open_dealing_sums_loop0_loop0.body
      program dealt weights l iter1 terms1)
    (iter, terms)

/-- [moulin_unaided::keygen::program::open_dealing_sums]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.open_dealing_sums_loop0.body
  (dealt : moulin_mpc.program.Wires) (sum_masks : moulin_mpc.program.Wires)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (sums : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, sums))
  | some l =>
    let i ← moulin_mpc.program.Wires.impl.len dealt
    let i1 ← i + 1#usize
    let terms := alloc.vec.Vec.with_capacity moulin_mpc.program.Term i1
    let i2 ← moulin_mpc.program.Wires.impl.len dealt
    let terms1 ←
      keygen.program.open_dealing_sums_loop0_loop0
        { start := 0#usize, «end» := i2 } program dealt weights l terms
    let w ← moulin_mpc.program.Program.at program sum_masks l
    let t ← moulin_mpc.program.Wire.times w moulin_core.field.Fp.ONE
    let terms2 ← alloc.vec.Vec.push terms1 t
    let s := alloc.vec.Vec.deref terms2
    let (w1, program1) ← moulin_mpc.program.Program.sum program s
    let sums1 ← alloc.vec.Vec.push sums w1
    ok (cont (iter1, program1, sums1))

/-- [moulin_unaided::keygen::program::open_dealing_sums]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.open_dealing_sums_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (dealt : moulin_mpc.program.Wires)
  (sum_masks : moulin_mpc.program.Wires)
  (weights : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (sums : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, program1, sums1) =>
      keygen.program.open_dealing_sums_loop0.body dealt sum_masks weights iter1
      program1 sums1)
    (iter, program, sums)

/-- [moulin_unaided::keygen::program::open_dealing_sums]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.open_dealing_sums
  (program : moulin_mpc.program.Program) (toss : moulin_mpc.toss.Coin)
  (dealt : moulin_mpc.program.Wires) (sum_masks : moulin_mpc.program.Wires) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    moulin_mpc.program.Program)
  := do
  let r ← keygen.program.dealing_weights toss
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sums :=
      alloc.vec.Vec.with_capacity moulin_mpc.program.Wire placement.DEAL_SUMS
    let (program1, sums1) ←
      keygen.program.open_dealing_sums_loop0
        { start := 0#usize, «end» := placement.DEAL_SUMS } program dealt
        sum_masks val sums
    let s := alloc.vec.Vec.deref sums1
    let (sums2, program2) ← moulin_mpc.program.Program.list program1 s
    let (_, program3) ← moulin_mpc.program.Program.open program2 sums2
    ok (core.result.Result.Ok (), program3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, program)

/-- [moulin_unaided::keygen::program::gram_weights]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.gram_weights
  (params : moulin_core.params.Params) :
  Result ((Array moulin_core.field.Fp 2#usize) × moulin_core.field.Fp)
  := do
  let form ← online.gram_form params
  let weights ← moulin_core.statistic.Gram.weights form params
  let i ← Array.index_usize weights 0#usize
  let f ← moulin_core.field.Fp.from_i64 i
  let i1 ← Array.index_usize weights 1#usize
  let f1 ← moulin_core.field.Fp.from_i64 i1
  let f2 ← moulin_core.statistic.Gram.to_scale_free form params
  ok (Array.make 2#usize [ f, f1 ], f2)

/-- [moulin_unaided::keygen::program::carry_t]: loop body 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.carry_t_loop0_loop0.body
  (program : moulin_mpc.program.Program) (s_slots : moulin_mpc.program.Wires)
  (masked_s2_slots : moulin_mpc.program.Wires) (mask : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some row =>
    if mask < moulin_core.params.PART_1
    then
      let i ← moulin_core.ntt.N * mask
      let i1 ← row / 2#usize
      let i2 ← i + i1
      let w ← moulin_mpc.program.Program.at program s_slots i2
      let wires1 ← alloc.vec.Vec.push wires w
      ok (cont (iter1, wires1))
    else
      let i ← row % 2#usize
      let i1 ← 3#usize * i
      let i2 ← i1 + mask
      let i3 ← i2 - moulin_core.params.PART_1
      let i4 ← moulin_core.ntt.N * i3
      let i5 ← row / 2#usize
      let i6 ← i4 + i5
      let w ← moulin_mpc.program.Program.at program masked_s2_slots i6
      let wires1 ← alloc.vec.Vec.push wires w
      ok (cont (iter1, wires1))

/-- [moulin_unaided::keygen::program::carry_t]: loop 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.carry_t_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (s_slots : moulin_mpc.program.Wires)
  (masked_s2_slots : moulin_mpc.program.Wires) (mask : Std.Usize)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, wires1) => keygen.program.carry_t_loop0_loop0.body program
      s_slots masked_s2_slots mask iter1 wires1)
    (iter, wires)

/-- [moulin_unaided::keygen::program::carry_t]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.carry_t_loop0.body
  (s_slots : moulin_mpc.program.Wires)
  (masked_s2_slots : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (carried : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, carried))
  | some mask =>
    let wires :=
      alloc.vec.Vec.with_capacity moulin_mpc.program.Wire placement.T_ROWS
    let wires1 ←
      keygen.program.carry_t_loop0_loop0
        { start := 0#usize, «end» := placement.T_ROWS } program s_slots
        masked_s2_slots mask wires
    let s := alloc.vec.Vec.deref wires1
    let (w, program1) ← moulin_mpc.program.Program.list program s
    let carried1 ← alloc.vec.Vec.push carried w
    ok (cont (iter1, program1, carried1))

/-- [moulin_unaided::keygen::program::carry_t]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.carry_t_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (s_slots : moulin_mpc.program.Wires)
  (masked_s2_slots : moulin_mpc.program.Wires)
  (carried : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, carried1) => keygen.program.carry_t_loop0.body
      s_slots masked_s2_slots iter1 program1 carried1)
    (iter, program, carried)

/-- [moulin_unaided::keygen::program::carry_t]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.carry_t
  (program : moulin_mpc.program.Program) (rows : moulin_mpc.mac.Placed)
  (s_slots : moulin_mpc.program.Wires)
  (masked_s2_slots : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × moulin_mpc.mac.Placed)
  := do
  let carried :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires placement.T_MASKS
  let (program1, carried1) ←
    keygen.program.carry_t_loop0
      { start := 0#usize, «end» := placement.T_MASKS } program s_slots
      masked_s2_slots carried
  let s := alloc.vec.Vec.deref carried1
  let (rows1, program2) ←
    moulin_mpc.mac.Placed.carry_in_rows rows program1 0#usize s
  ok (program2, rows1)

/-- [moulin_unaided::keygen::program::gram_products]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.gram_products_loop.body
  (program : moulin_mpc.program.Program) (slots : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire) × (alloc.vec.Vec moulin_mpc.program.Wire))
    ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some i =>
    let i1 ← i / placement.GRAM
    let i2 ← moulin_core.ntt.N * i1
    let i3 ← i % placement.GRAM
    let i4 ← i2 + i3
    let w ← moulin_mpc.program.Program.at program slots i4
    let left1 ← alloc.vec.Vec.push left w
    let i5 ← i / placement.GRAM
    let i6 ← moulin_core.ntt.N * i5
    let i7 ← i6 + moulin_core.ntt.N
    let i8 ← i7 - 1#usize
    let i9 ← i % placement.GRAM
    let i10 ← i8 - i9
    let w1 ← moulin_mpc.program.Program.at program slots i10
    let right1 ← alloc.vec.Vec.push right w1
    ok (cont (iter1, left1, right1))

/-- [moulin_unaided::keygen::program::gram_products]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.gram_products_loop
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (slots : moulin_mpc.program.Wires)
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, left1, right1) => keygen.program.gram_products_loop.body
      program slots iter1 left1 right1)
    (iter, left, right)

/-- [moulin_unaided::keygen::program::gram_products]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.gram_products
  (program : moulin_mpc.program.Program) (slots : moulin_mpc.program.Wires)
  (masks : Array moulin_mpc.program.Wires 2#usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← moulin_core.params.POLYNOMIALS * placement.GRAM
  let (left, right) ←
    keygen.program.gram_products_loop { start := 0#usize, «end» := i } program
      slots (alloc.vec.Vec.new moulin_mpc.program.Wire) (alloc.vec.Vec.new
      moulin_mpc.program.Wire)
  let s := alloc.vec.Vec.deref left
  let (left1, program1) ← moulin_mpc.program.Program.list program s
  let s1 := alloc.vec.Vec.deref right
  let (right1, program2) ← moulin_mpc.program.Program.list program1 s1
  let w ← Array.index_usize masks 0#usize
  let w1 ← Array.index_usize masks 1#usize
  moulin_mpc.program.Program.product program2 left1 right1 w w1

/-- [moulin_unaided::keygen::program::gram_values]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.gram_values_loop0.body
  (products : moulin_mpc.program.Wires)
  (weights : Array moulin_core.field.Fp 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some b =>
    let weight ←
      if b < moulin_core.params.PART_1
      then Array.index_usize weights 0#usize
      else Array.index_usize weights 1#usize
    let i ← placement.GRAM * b
    let i1 ← b + 1#usize
    let i2 ← placement.GRAM * i1
    let w ← moulin_mpc.program.Wires.slice products i i2
    let f ← moulin_mpc.program.Factor.number weight
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires := w, factor := f } :
        moulin_mpc.program.Input)
    ok (cont (iter1, inputs1))

/-- [moulin_unaided::keygen::program::gram_values]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.gram_values_loop0
  (iter : core.ops.range.Range Std.Usize) (products : moulin_mpc.program.Wires)
  (weights : Array moulin_core.field.Fp 2#usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => keygen.program.gram_values_loop0.body products
      weights iter1 inputs1)
    (iter, inputs)

/-- [moulin_unaided::keygen::program::gram_values]: loop body 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.gram_values_loop1.body
  (program : moulin_mpc.program.Program) (half : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some k =>
    if k < placement.GRAM
    then
      let w ← moulin_mpc.program.Program.at program half k
      let slots1 ← alloc.vec.Vec.push slots w
      ok (cont (iter1, slots1))
    else
      let i ← moulin_core.ntt.N - 1#usize
      let k1 ← i - k
      let w ← moulin_mpc.program.Program.at program half k1
      let slots1 ← alloc.vec.Vec.push slots w
      ok (cont (iter1, slots1))

/-- [moulin_unaided::keygen::program::gram_values]: loop 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.gram_values_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (half : moulin_mpc.program.Wires)
  (slots : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, slots1) => keygen.program.gram_values_loop1.body program half
      iter1 slots1)
    (iter, slots)

/-- [moulin_unaided::keygen::program::gram_values]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.gram_values
  (program : moulin_mpc.program.Program) (products : moulin_mpc.program.Wires)
  (weights : Array moulin_core.field.Fp 2#usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let inputs :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Input
      moulin_core.params.POLYNOMIALS
  let inputs1 ←
    keygen.program.gram_values_loop0
      { start := 0#usize, «end» := moulin_core.params.POLYNOMIALS } products
      weights inputs
  let s := alloc.vec.Vec.deref inputs1
  let (half, program1) ← moulin_mpc.program.Program.lanes program s
  let slots :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire moulin_core.ntt.N
  let slots1 ←
    keygen.program.gram_values_loop1
      { start := 0#usize, «end» := moulin_core.ntt.N } program1 half slots
  let s1 := alloc.vec.Vec.deref slots1
  let (slots2, program2) ← moulin_mpc.program.Program.list program1 s1
  let (w, program3) ←
    moulin_mpc.program.Program.map program2 slots2
      moulin_mpc.maps.Map.InverseNtt
  let w1 ← moulin_mpc.program.Wires.slice w 0#usize placement.GRAM
  ok (w1, program3)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::new]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeyTest.new_loop.body
  (placement1 : placement.Placement) (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (sound : Bool)
  (candidates : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.program.Wires)) (moulin_mpc.program.Program × Bool ×
    (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, sound, candidates))
  | some c =>
    let (slots, program1) ←
      placement.Placement.candidate_bits placement1 program c
    let (w, program2, sound1) ← moulin_mpc.gadgets.bits program1 slots sound
    let candidates1 ← alloc.vec.Vec.push candidates w
    ok (cont (iter1, program2, sound1, candidates1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::new]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeyTest.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (sound : Bool) (candidates : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, sound1, candidates1) =>
      keygen.program.KeyTest.new_loop.body placement1 iter1 program1 sound1
      candidates1)
    (iter, program, sound, candidates)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::new]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeyTest.new
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (sound : Bool) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program × Bool)
  := do
  let candidates :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires
      placement.KEY_CANDIDATES
  let (program1, sound1, candidates1) ←
    keygen.program.KeyTest.new_loop
      { start := 0#usize, «end» := placement.KEY_CANDIDATES } program
      placement1 sound candidates
  let ranges ← moulin_mpc.gadgets.Comparisons.new
  let tests ← moulin_mpc.gadgets.Comparisons.new
  let a := Array.repeat 2#usize 0#usize
  ok
    ({
       candidates := candidates1,
       pairs := (alloc.vec.Vec.new moulin_mpc.program.Wires),
       ranges,
       in_range := moulin_mpc.program.Opened.NOWHERE,
       chosen := a,
       masked := moulin_mpc.program.Opened.NOWHERE,
       tests
     }, program1, sound1)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::pairs]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeyTest.impl.pairs_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (program : moulin_mpc.program.Program) (masks : moulin_mpc.gadgets.Masks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.program.KeyTest × moulin_mpc.program.Program ×
    moulin_mpc.gadgets.Masks) (keygen.program.KeyTest ×
    moulin_mpc.program.Program × moulin_mpc.gadgets.Masks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program, masks))
  | some c =>
    let i ← moulin_core.dist.CANDIDATE_BITS / 2#usize
    let (taken, masks1) ← moulin_mpc.gadgets.Masks.take masks i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let (w1, program1) ← moulin_mpc.gadgets.bit_pairs program w taken
    let v ← alloc.vec.Vec.push self.pairs w1
    ok (cont (iter1, { self with pairs := v }, program1, masks1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::pairs]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeyTest.impl.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (program : moulin_mpc.program.Program) (masks : moulin_mpc.gadgets.Masks) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program ×
    moulin_mpc.gadgets.Masks)
  := do
  loop
    (fun (iter1, self1, program1, masks1) =>
      keygen.program.KeyTest.impl.pairs_loop.body iter1 self1 program1 masks1)
    (iter, self, program, masks)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::pairs]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.program.KeyTest.impl.pairs
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program)
  (masks : moulin_mpc.gadgets.Masks) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program ×
    moulin_mpc.gadgets.Masks)
  := do
  keygen.program.KeyTest.impl.pairs_loop
    { start := 0#usize, «end» := placement.KEY_CANDIDATES } self program masks

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::compare_with_p]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeyTest.compare_with_p_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.program.KeyTest × moulin_mpc.program.Program)
    (keygen.program.KeyTest × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some c =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.pairs c
    let i ← moulin_core.field.P
    let (c1, program1) ←
      moulin_mpc.gadgets.Comparisons.push self.ranges program w w1 i
    ok (cont (iter1, { self with ranges := c1 }, program1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::compare_with_p]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeyTest.compare_with_p_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (program : moulin_mpc.program.Program) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      keygen.program.KeyTest.compare_with_p_loop.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::compare_with_p]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.program.KeyTest.compare_with_p
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program)
  := do
  keygen.program.KeyTest.compare_with_p_loop
    { start := 0#usize, «end» := placement.KEY_CANDIDATES } self program

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::open_ranges]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeyTest.open_ranges_loop.body
  (self : keygen.program.KeyTest) (iter : core.ops.range.Range Std.Usize)
  (results : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (keygen.program.KeyTest × (alloc.vec.Vec
    moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, results))
  | some c =>
    let w ← moulin_mpc.gadgets.Comparisons.result self.ranges c
    let results1 ← alloc.vec.Vec.push results w
    ok (cont (iter1, results1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::open_ranges]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeyTest.open_ranges_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (results : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (keygen.program.KeyTest × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, results1) => keygen.program.KeyTest.open_ranges_loop.body self
      iter1 results1)
    (iter, results)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::open_ranges]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeyTest.open_ranges
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program)
  := do
  let results :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire
      placement.KEY_CANDIDATES
  let (self1, results1) ←
    keygen.program.KeyTest.open_ranges_loop
      { start := 0#usize, «end» := placement.KEY_CANDIDATES } self results
  let s := alloc.vec.Vec.deref results1
  let (results2, program1) ← moulin_mpc.program.Program.list program s
  let (o, program2) ← moulin_mpc.program.Program.open program1 results2
  ok ({ self1 with in_range := o }, program2)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::open_masked]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeyTest.open_masked
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program)
  (x : moulin_mpc.program.Wires) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    keygen.program.KeyTest × moulin_mpc.program.Program)
  := do
  let s ←
    moulin_mpc.program.Program.opened_run program self.in_range.first
      placement.KEY_CANDIDATES
  let (first, sound) ← moulin_mpc.gadgets.first_one s 0#usize true
  let s1 ←
    moulin_mpc.program.Program.opened_run program self.in_range.first
      placement.KEY_CANDIDATES
  let i ← first + 1#usize
  let (second, sound1) ← moulin_mpc.gadgets.first_one s1 i sound
  let r ← moulin_mpc.gadgets.formed sound1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if second = placement.KEY_CANDIDATES
    then
      ok (core.result.Result.Err moulin_mpc.error.Abort.FewCandidates, self,
        program)
    else
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.program.Wires) self.candidates first
      let (r0, program1) ←
        moulin_mpc.gadgets.numbers program w moulin_core.dist.CANDIDATE_BITS
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.program.Wires) self.candidates second
      let (r1, program2) ←
        moulin_mpc.gadgets.numbers program1 w1 moulin_core.dist.CANDIDATE_BITS
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ r0, r1 ]))
      let (r2, program3) ← moulin_mpc.program.Program.concat program2 s2
      let (masked, program4) ←
        moulin_mpc.program.Program.combine program3 x moulin_core.field.Fp.ONE
          r2 moulin_core.field.Fp.ONE
      let (o, program5) ← moulin_mpc.program.Program.open program4 masked
      ok (core.result.Result.Ok (),
        {
          self
            with
            chosen := (Array.make 2#usize [ first, second ]), masked := o
        }, program5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self, program)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::compare_with_ends]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeyTest.compare_with_ends_loop.body
  (caps : Array Std.U64 2#usize) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    keygen.program.KeyTest × moulin_mpc.program.Program)
    (keygen.program.KeyTest × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some i =>
    let c ← Array.index_usize self.chosen i
    let i1 ← self.masked.first + i
    let o1 ← moulin_mpc.program.Program.opened program i1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.pairs c
    let i2 ← moulin_core.field.Fp.value o1
    let i3 ← i2 + 1#u64
    let (c1, program1) ←
      moulin_mpc.gadgets.Comparisons.push self.tests program w w1 i3
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let w3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.pairs c
    let i4 ← Array.index_usize caps i
    let f ← moulin_core.field.Fp.reduce i4
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub o1 f
    let i5 ← moulin_core.field.Fp.value f1
    let (c2, program2) ←
      moulin_mpc.gadgets.Comparisons.push c1 program1 w2 w3 i5
    ok (cont (iter1, { self with tests := c2 }, program2))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::compare_with_ends]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeyTest.compare_with_ends_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (program : moulin_mpc.program.Program) (caps : Array Std.U64 2#usize) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      keygen.program.KeyTest.compare_with_ends_loop.body caps iter1 self1
      program1)
    (iter, self, program)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::compare_with_ends]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[reducible]
def _root_.moulin_unaided.keygen.program.KeyTest.compare_with_ends
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program)
  (caps : Array Std.U64 2#usize) :
  Result (keygen.program.KeyTest × moulin_mpc.program.Program)
  := do
  keygen.program.KeyTest.compare_with_ends_loop
    { start := 0#usize, «end» := 2#usize } self program caps

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::bits]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeyTest.bits_loop.body
  (self : keygen.program.KeyTest) (caps : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (passed : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, passed))
  | some i =>
    let i1 ← self.masked.first + i
    let f ← moulin_mpc.program.Program.opened program i1
    let i2 ← moulin_core.field.Fp.value f
    let i3 ← Array.index_usize caps i
    let i4 ← 2#usize * i
    let up ← moulin_mpc.gadgets.Comparisons.result self.tests i4
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let down ← moulin_mpc.gadgets.Comparisons.result self.tests i6
    let w ← moulin_mpc.program.Program.one program
    let f1 ←
      if i2 < i3
      then ok moulin_core.field.Fp.ONE
      else ok moulin_core.field.Fp.ZERO
    let last ← moulin_mpc.program.Wire.times w f1
    let t ← moulin_mpc.program.Wire.times up moulin_core.field.Fp.ONE
    let f2 ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let t1 ← moulin_mpc.program.Wire.times down f2
    let s ← lift (Array.to_slice (Array.make 3#usize [ t, t1, last ]))
    let (w1, program1) ← moulin_mpc.program.Program.sum program s
    let passed1 ← alloc.vec.Vec.push passed w1
    ok (cont (iter1, program1, passed1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::bits]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeyTest.bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeyTest)
  (program : moulin_mpc.program.Program) (caps : Array Std.U64 2#usize)
  (passed : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, program1, passed1) => keygen.program.KeyTest.bits_loop.body
      self caps iter1 program1 passed1)
    (iter, program, passed)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeyTest}::bits]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeyTest.bits
  (self : keygen.program.KeyTest) (program : moulin_mpc.program.Program)
  (caps : Array Std.U64 2#usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let passed := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire 2#usize
  let (program1, passed1) ←
    keygen.program.KeyTest.bits_loop { start := 0#usize, «end» := 2#usize }
      self program caps passed
  let s := alloc.vec.Vec.deref passed1
  moulin_mpc.program.Program.list program1 s

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::new]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.new
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (params : moulin_core.params.Params) :
  Result ((core.result.Result keygen.program.KeygenProgram
    moulin_mpc.error.Abort) × moulin_mpc.program.Program)
  := do
  let trit_sources := Array.repeat 2#usize moulin_mpc.program.Wires.NONE
  let b ←
    moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq params.key
      moulin_core.params.KeyDist.Wide
  let (program1, sound, s, trit_sources1) ←
    if b
    then
      do
      let (signs, program2) ← placement.Placement.key_signs placement1 program
      let (s1, program3, sound1) ←
        moulin_mpc.gadgets.wide_key program2 signs true
      ok (program3, sound1, s1, trit_sources)
    else
      do
      let (trit_sources2, program2) ←
        placement.Placement.trit_sources placement1 program
      ok (program2, true, moulin_mpc.program.Wires.NONE, trit_sources2)
  let (sources, program2) ←
    placement.Placement.quotient_bits placement1 program1
  let (quotient_bits, program3, sound1) ←
    moulin_mpc.gadgets.bits program2 sources sound
  let (test, program4, sound2) ←
    keygen.program.KeyTest.new program3 placement1 sound1
  let r ← moulin_mpc.gadgets.formed sound2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← placement.Placement.rows placement1
    let (w, program5) ← placement.Placement.dealt_masks placement1 program4
    let (w1, program6) ← placement.Placement.sum_masks placement1 program5
    let (w2, program7) ← placement.Placement.test_masks placement1 program6
    let m ← moulin_mpc.gadgets.Masks.new w2
    let (w3, program8) ←
      moulin_mpc.gadgets.numbers program7 quotient_bits placement.QUOTIENT_BITS
    let (a, program9) ← placement.Placement.gram_masks placement1 program8
    ok (core.result.Result.Ok
      {
        params,
        round := 0#usize,
        sets := v,
        dealt := w,
        sum_masks := w1,
        masks := m,
        trit_sources := trit_sources1,
        trits := moulin_mpc.gadgets.Trits.NONE,
        s,
        quotient_masks := w3,
        gram_masks := a,
        gram_products := moulin_mpc.program.Wires.NONE,
        key_vector := moulin_mpc.program.Wires.NONE,
        unscaled := moulin_mpc.program.Wires.NONE,
        squares := moulin_mpc.program.Wires.NONE,
        test,
        shift := moulin_mpc.program.Opened.NOWHERE
      }, program9)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.program.KeygenProgram (core.convert.FromSame
        moulin_mpc.error.Abort) residual
    ok (r1, program4)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::carry_key]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.carry_key
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  :
  Result (keygen.program.KeygenProgram × moulin_mpc.program.Program)
  := do
  let (p, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.CONVERSION
  let (program1, p1) ← convert.carry program p self.s
  let (slots, program2) ←
    moulin_mpc.program.Program.map program1 self.s moulin_mpc.maps.Map.Ntt
  let i ← moulin_core.fips.LEN_L
  let i1 ← moulin_core.fips.LEN_K
  let i2 ← i + i1
  let i3 ← moulin_core.fips.LEN_L
  let s2 ← moulin_mpc.program.Wires.slice self.s i3 i2
  let i4 ← lift (UScalar.hcast .I64 moulin_core.field.Q)
  let f ← moulin_core.field.Fp.from_i64 i4
  let (masked, program3) ←
    moulin_mpc.program.Program.combine program2 s2 moulin_core.field.Fp.ONE
      self.quotient_masks f
  let (masked1, program4) ←
    moulin_mpc.program.Program.map program3 masked moulin_mpc.maps.Map.Ntt
  let v := index_mut_back p1
  let (p2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) v placement.T
  let (program5, p3) ← keygen.program.carry_t program4 p2 slots masked1
  let (w, program6) ←
    keygen.program.gram_products program5 slots self.gram_masks
  let v1 := index_mut_back1 p3
  ok ({ self with sets := v1, gram_products := w }, program6)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::carry_key_vector]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.carry_key_vector
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  :
  Result (keygen.program.KeygenProgram × moulin_mpc.program.Program)
  := do
  let (weights, unscale) ← keygen.program.gram_weights self.params
  let (gram, program1) ←
    keygen.program.gram_values program self.gram_products weights
  let f ← moulin_mpc.program.Factor.number unscale
  let s ←
    lift (Array.to_slice
      (Array.make 1#usize [
        ({ wires := gram, factor := f } : moulin_mpc.program.Input)
        ]))
  let (w, program2) ← moulin_mpc.program.Program.lanes program1 s
  let ones ← moulin_mpc.program.Program.ones program2 2#usize
  let f1 ← moulin_mpc.program.Factor.number moulin_core.field.Fp.ZERO
  let s1 ←
    lift (Array.to_slice
      (Array.make 1#usize [
        ({ wires := ones, factor := f1 } : moulin_mpc.program.Input)
        ]))
  let (zeros, program3) ← moulin_mpc.program.Program.lanes program2 s1
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ self.s, gram, zeros ]))
  let (w1, program4) ← moulin_mpc.program.Program.concat program3 s2
  let (p, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.KEYGEN_PRODUCT
  let (p1, program5) ← moulin_mpc.mac.Placed.carry_in_row p program4 0#usize w1
  let i ← placement.GRAM - 1#usize
  let (masks, m) ← moulin_mpc.gadgets.Masks.take self.masks i
  let w2 ← moulin_mpc.program.Wires.slice w 1#usize placement.GRAM
  let (w3, program6) ← moulin_mpc.program.Program.square program5 w2 masks
  let v := index_mut_back p1
  ok
    ({
       self
         with
         sets := v, masks := m, key_vector := w1, unscaled := w, squares := w3
     }, program6)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::key_steps]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.key_steps
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    keygen.program.KeygenProgram × moulin_mpc.program.Program)
  := do
  let b ←
    moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq self.params.key
      moulin_core.params.KeyDist.Fips204
  if b
  then
    if self.round = 1#usize
    then
      let w ← Array.index_usize self.trit_sources 0#usize
      let w1 ← Array.index_usize self.trit_sources 1#usize
      let (t, program1) ← moulin_mpc.gadgets.Trits.new program w w1
      if self.round = 3#usize
      then
        let (self1, program2) ←
          keygen.program.KeygenProgram.carry_key { self with trits := t }
            program1
        ok (core.result.Result.Ok (), self1, program2)
      else
        let i ← 3#usize + 1#usize
        if self.round = i
        then
          let (self1, program2) ←
            keygen.program.KeygenProgram.carry_key_vector
              { self with trits := t } program1
          ok (core.result.Result.Ok (), self1, program2)
        else ok (core.result.Result.Ok (), { self with trits := t }, program1)
    else
      if self.round = 2#usize
      then
        let (t, program1) ← moulin_mpc.gadgets.Trits.open self.trits program
        if self.round = 3#usize
        then
          let (self1, program2) ←
            keygen.program.KeygenProgram.carry_key { self with trits := t }
              program1
          ok (core.result.Result.Ok (), self1, program2)
        else
          let i ← 3#usize + 1#usize
          if self.round = i
          then
            let (self1, program2) ←
              keygen.program.KeygenProgram.carry_key_vector
                { self with trits := t } program1
            ok (core.result.Result.Ok (), self1, program2)
          else
            ok (core.result.Result.Ok (), { self with trits := t }, program1)
      else
        if self.round = 3#usize
        then
          let (r, program1) ← moulin_mpc.gadgets.Trits.trits self.trits program
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (w, program2) ← moulin_mpc.gadgets.fips_key program1 val
            if self.round = 3#usize
            then
              let (self1, program3) ←
                keygen.program.KeygenProgram.carry_key { self with s := w }
                  program2
              ok (core.result.Result.Ok (), self1, program3)
            else
              let i ← 3#usize + 1#usize
              if self.round = i
              then
                let (self1, program3) ←
                  keygen.program.KeygenProgram.carry_key_vector
                    { self with s := w } program2
                ok (core.result.Result.Ok (), self1, program3)
              else
                ok (core.result.Result.Ok (), { self with s := w }, program2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
            ok (r1, self, program1)
        else
          if self.round = 3#usize
          then
            let (self1, program1) ←
              keygen.program.KeygenProgram.carry_key self program
            ok (core.result.Result.Ok (), self1, program1)
          else
            let i ← 3#usize + 1#usize
            if self.round = i
            then
              let (self1, program1) ←
                keygen.program.KeygenProgram.carry_key_vector self program
              ok (core.result.Result.Ok (), self1, program1)
            else ok (core.result.Result.Ok (), self, program)
  else
    if self.round = 1#usize
    then
      let (self1, program1) ←
        keygen.program.KeygenProgram.carry_key self program
      ok (core.result.Result.Ok (), self1, program1)
    else
      let i ← 1#usize + 1#usize
      if self.round = i
      then
        let (self1, program1) ←
          keygen.program.KeygenProgram.carry_key_vector self program
        ok (core.result.Result.Ok (), self1, program1)
      else ok (core.result.Result.Ok (), self, program)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::tested]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeygenProgram.tested_loop.body
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Term)) (keygen.program.KeygenProgram × (alloc.vec.Vec
    moulin_mpc.program.Term)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some i =>
    let w ← moulin_mpc.program.Program.at program self.squares i
    let t ← moulin_mpc.program.Wire.times w moulin_core.field.Fp.ONE
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::tested]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeygenProgram.tested_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.KeygenProgram)
  (program : moulin_mpc.program.Program)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (keygen.program.KeygenProgram × (alloc.vec.Vec
    moulin_mpc.program.Term))
  := do
  loop
    (fun (iter1, terms1) => keygen.program.KeygenProgram.tested_loop.body self
      program iter1 terms1)
    (iter, terms)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::tested]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.tested
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← placement.GRAM - 1#usize
  let terms := alloc.vec.Vec.with_capacity moulin_mpc.program.Term i
  let i1 ← placement.GRAM - 1#usize
  let (self1, terms1) ←
    keygen.program.KeygenProgram.tested_loop { start := 0#usize, «end» := i1 }
      self program terms
  let first ← moulin_mpc.program.Program.at program self1.unscaled 0#usize
  let s := alloc.vec.Vec.deref terms1
  let (sum, program1) ← moulin_mpc.program.Program.sum program s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ first, sum ]))
  moulin_mpc.program.Program.list program1 s1

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::open_shift]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.KeygenProgram.open_shift_loop.body
  (program : moulin_mpc.program.Program)
  (macs : Array moulin_mpc.program.Wires 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (ordered : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ordered)
  | some i =>
    let i1 ← i % moulin_mpc.mac.KEYS
    let w ← Array.index_usize macs i1
    let i2 ← i / moulin_mpc.mac.KEYS
    let w1 ← moulin_mpc.program.Program.at program w i2
    let ordered1 ← alloc.vec.Vec.push ordered w1
    ok (cont (iter1, ordered1))

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::open_shift]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.KeygenProgram.open_shift_loop
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (macs : Array moulin_mpc.program.Wires 3#usize)
  (ordered : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, ordered1) => keygen.program.KeygenProgram.open_shift_loop.body
      program macs iter1 ordered1)
    (iter, ordered)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::open_shift]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.open_shift
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  :
  Result (keygen.program.KeygenProgram × moulin_mpc.program.Program)
  := do
  let b ← moulin_mpc.gadgets.Masks.spent self.masks
  massert b
  let (passed, program1) ←
    keygen.program.KeyTest.bits self.test program self.params.caps
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.KEYGEN_PRODUCT
  let (macs, program2) ← load.key_macs program1 p
  let ordered :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire placement.KEY_VECTOR
  let ordered1 ←
    keygen.program.KeygenProgram.open_shift_loop
      { start := 0#usize, «end» := placement.KEY_VECTOR } program2 macs ordered
  let s := alloc.vec.Vec.deref ordered1
  let (macs1, program3) ← moulin_mpc.program.Program.list program2 s
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.KEYGEN_PRODUCT
  let (chi, program4) ← moulin_mpc.mac.Placed.first_key p1 program3
  let s1 ←
    lift (Array.to_slice (Array.make 3#usize [ self.key_vector, chi, macs1 ]))
  let (k, program5) ← moulin_mpc.program.Program.concat program4 s1
  let (o, program6) ←
    moulin_mpc.program.Program.open_masked program5 k self.dealt
  let (p2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.TEST_BITS
  let (p3, program7) ←
    moulin_mpc.mac.Placed.carry_in_row p2 program6 0#usize passed
  let v := index_mut_back p3
  ok ({ self with sets := v, shift := o }, program7)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::stage]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.stage
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  (toss : moulin_mpc.toss.Coin) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) ×
    keygen.program.KeygenProgram × moulin_mpc.program.Program)
  := do
  let i ← self.round + 1#usize
  if i = 1#usize
  then
    let (r, program1) ←
      keygen.program.open_dealing_sums program toss self.dealt self.sum_masks
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
      let (program2, s1) ← moulin_mpc.mac.link_keys program1 s
      let v := deref_mut_back s1
      let (r1, self1, program3) ←
        keygen.program.KeygenProgram.key_steps
          { self with round := i, sets := v } program2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        match self1.round.val with
        | 1 =>
          let (kt, program4, m) ←
            keygen.program.KeyTest.impl.pairs self1.test program3 self1.masks
          ok (core.result.Result.Ok true,
            { self1 with masks := m, test := kt }, program4)
        | 7 =>
          let (kt, program4) ←
            keygen.program.KeyTest.open_ranges self1.test program3
          ok (core.result.Result.Ok true, { self1 with test := kt }, program4)
        | 8 =>
          let (tested, program4) ←
            keygen.program.KeygenProgram.tested self1 program3
          let (r2, kt, program5) ←
            keygen.program.KeyTest.open_masked self1.test program4 tested
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok true, { self1 with test := kt },
              program5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
            ok (r3, { self1 with test := kt }, program5)
        | 14 =>
          let (self2, program4) ←
            keygen.program.KeygenProgram.open_shift self1 program3
          ok (core.result.Result.Ok true, self2, program4)
        | _ =>
          if 2#usize <= self1.round
          then
            if self1.round <= 6#usize
            then
              let (kt, program4) ←
                if self1.round = 2#usize
                then keygen.program.KeyTest.compare_with_p self1.test program3
                else ok (self1.test, program3)
              let (c, program5, m) ←
                moulin_mpc.gadgets.Comparisons.round kt.ranges program4
                  self1.masks
              ok (core.result.Result.Ok true,
                { self1 with masks := m, test := { kt with ranges := c } },
                program5)
            else
              if 9#usize <= self1.round
              then
                if self1.round <= 13#usize
                then
                  let (p, kt, program4) ←
                    if self1.round = 9#usize
                    then
                      do
                      let (kt1, program5) ←
                        keygen.program.KeyTest.compare_with_ends self1.test
                          program3 self1.params.caps
                      ok (self1.params, kt1, program5)
                    else ok (self1.params, self1.test, program3)
                  let (c, program5, m) ←
                    moulin_mpc.gadgets.Comparisons.round kt.tests program4
                      self1.masks
                  ok (core.result.Result.Ok true,
                    {
                      self1
                        with
                        params := p, masks := m, test := { kt with tests := c }
                    }, program5)
                else ok (core.result.Result.Ok false, self1, program3)
              else ok (core.result.Result.Ok false, self1, program3)
          else
            if 9#usize <= self1.round
            then
              if self1.round <= 13#usize
              then
                let (p, kt, program4) ←
                  if self1.round = 9#usize
                  then
                    do
                    let (kt1, program5) ←
                      keygen.program.KeyTest.compare_with_ends self1.test
                        program3 self1.params.caps
                    ok (self1.params, kt1, program5)
                  else ok (self1.params, self1.test, program3)
                let (c, program5, m) ←
                  moulin_mpc.gadgets.Comparisons.round kt.tests program4
                    self1.masks
                ok (core.result.Result.Ok true,
                  {
                    self1
                      with
                      params := p, masks := m, test := { kt with tests := c }
                  }, program5)
              else ok (core.result.Result.Ok false, self1, program3)
            else ok (core.result.Result.Ok false, self1, program3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r2, self1, program3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, { self with round := i }, program1)
  else
    let (r, self1, program1) ←
      keygen.program.KeygenProgram.key_steps { self with round := i } program
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self1.round.val with
      | 1 =>
        let (kt, program2, m) ←
          keygen.program.KeyTest.impl.pairs self1.test program1 self1.masks
        ok (core.result.Result.Ok true, { self1 with masks := m, test := kt },
          program2)
      | 7 =>
        let (kt, program2) ←
          keygen.program.KeyTest.open_ranges self1.test program1
        ok (core.result.Result.Ok true, { self1 with test := kt }, program2)
      | 8 =>
        let (tested, program2) ←
          keygen.program.KeygenProgram.tested self1 program1
        let (r1, kt, program3) ←
          keygen.program.KeyTest.open_masked self1.test program2 tested
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok true, { self1 with test := kt }, program3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
          ok (r2, { self1 with test := kt }, program3)
      | 14 =>
        let (self2, program2) ←
          keygen.program.KeygenProgram.open_shift self1 program1
        ok (core.result.Result.Ok true, self2, program2)
      | _ =>
        if 2#usize <= self1.round
        then
          if self1.round <= 6#usize
          then
            let (kt, program2) ←
              if self1.round = 2#usize
              then keygen.program.KeyTest.compare_with_p self1.test program1
              else ok (self1.test, program1)
            let (c, program3, m) ←
              moulin_mpc.gadgets.Comparisons.round kt.ranges program2
                self1.masks
            ok (core.result.Result.Ok true,
              { self1 with masks := m, test := { kt with ranges := c } },
              program3)
          else
            if 9#usize <= self1.round
            then
              if self1.round <= 13#usize
              then
                let (p, kt, program2) ←
                  if self1.round = 9#usize
                  then
                    do
                    let (kt1, program3) ←
                      keygen.program.KeyTest.compare_with_ends self1.test
                        program1 self1.params.caps
                    ok (self1.params, kt1, program3)
                  else ok (self1.params, self1.test, program1)
                let (c, program3, m) ←
                  moulin_mpc.gadgets.Comparisons.round kt.tests program2
                    self1.masks
                ok (core.result.Result.Ok true,
                  {
                    self1
                      with
                      params := p, masks := m, test := { kt with tests := c }
                  }, program3)
              else ok (core.result.Result.Ok false, self1, program1)
            else ok (core.result.Result.Ok false, self1, program1)
        else
          if 9#usize <= self1.round
          then
            if self1.round <= 13#usize
            then
              let (p, kt, program2) ←
                if self1.round = 9#usize
                then
                  do
                  let (kt1, program3) ←
                    keygen.program.KeyTest.compare_with_ends self1.test
                      program1 self1.params.caps
                  ok (self1.params, kt1, program3)
                else ok (self1.params, self1.test, program1)
              let (c, program3, m) ←
                moulin_mpc.gadgets.Comparisons.round kt.tests program2
                  self1.masks
              ok (core.result.Result.Ok true,
                {
                  self1
                    with
                    params := p, masks := m, test := { kt with tests := c }
                }, program3)
            else ok (core.result.Result.Ok false, self1, program1)
          else ok (core.result.Result.Ok false, self1, program1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, self1, program1)

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::KeygenProgram}::keep]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.KeygenProgram.keep
  (self : keygen.program.KeygenProgram) (program : moulin_mpc.program.Program)
  :
  Result keygen.program.Kept
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.CONVERSION
  let r ← moulin_mpc.mac.Placed.keep p program
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.SEED
  let r1 ← moulin_mpc.mac.Placed.keep p1 program
  let p2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.TEST_BITS
  let r2 ← moulin_mpc.mac.Placed.keep p2 program
  let p3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.T
  let r3 ← moulin_mpc.mac.Placed.keep p3 program
  let i ← placement.KEY_WITH_MACS
  let s ← moulin_mpc.program.Program.opened_run program self.shift.first i
  let v ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  ok { conversion := r, seed := r1, test_bits := r2, t := r3, shift := v }

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::Kept}::masked]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.Kept.masked
  (self : keygen.program.Kept) (wide : Slice Std.I128) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  convert.masked self.conversion wide

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::Kept}::seed]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.Kept.impl.seed
  (self : keygen.program.Kept) :
  Result (moulin_mpc.mac.Opening × keygen.program.AfterSeed × (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let a := Array.repeat 4#usize moulin_core.field.F3.ZERO
  let s ← lift (Array.to_slice a)
  let seed ← moulin_mpc.mac.Rows.elements self.seed s
  ok (seed,
    { conversion := self.conversion, test_bits := self.test_bits, t := self.t },
    self.shift)

/-- [moulin_unaided::keygen::program::entry_slots]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.entry_slots_loop0.body
  (matrix : moulin_core.fips.Matrix) (j : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some i =>
    let i1 ← moulin_core.ntt.N * j
    let i2 ← i1 + i
    let f ← moulin_core.fips.Matrix.entry matrix i2 c
    let entry1 ← alloc.vec.Vec.push entry f
    ok (cont (iter1, entry1))

/-- [moulin_unaided::keygen::program::entry_slots]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.entry_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : moulin_core.fips.Matrix)
  (j : Std.Usize) (c : Std.Usize) (entry : alloc.vec.Vec moulin_core.field.Fq)
  :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, entry1) => keygen.program.entry_slots_loop0.body matrix j c
      iter1 entry1)
    (iter, entry)

/-- [moulin_unaided::keygen::program::entry_slots]: loop body 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.entry_slots_loop1.body
  (entry : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) entry i
    let value ← moulin_core.field.Fq.value f
    let i1 ← moulin_core.field.Q / 2#u32
    if value > i1
    then
      let i2 ← lift (UScalar.hcast .I64 value)
      let i3 ← lift (UScalar.hcast .I64 moulin_core.field.Q)
      let i4 ← i2 - i3
      let f1 ← moulin_core.field.Fp.from_i64 i4
      let slots1 ← alloc.vec.Vec.push slots f1
      ok (cont (iter1, slots1))
    else
      let i2 ← lift (UScalar.hcast .I64 value)
      let f1 ← moulin_core.field.Fp.from_i64 i2
      let slots1 ← alloc.vec.Vec.push slots f1
      ok (cont (iter1, slots1))

/-- [moulin_unaided::keygen::program::entry_slots]: loop 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.entry_slots_loop1
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.field.Fq)
  (slots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, slots1) => keygen.program.entry_slots_loop1.body entry iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::keygen::program::entry_slots]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.entry_slots
  (matrix : moulin_core.fips.Matrix) (j : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let entry :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fq moulin_core.ntt.N
  let entry1 ←
    keygen.program.entry_slots_loop0
      { start := 0#usize, «end» := moulin_core.ntt.N } matrix j c entry
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut entry1)
  let s1 ← moulin_core.fips.inverse_ntt s
  let slots :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp moulin_core.ntt.N
  let entry2 := deref_mut_back s1
  let slots1 ←
    keygen.program.entry_slots_loop1
      { start := 0#usize, «end» := moulin_core.ntt.N } entry2 slots
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut slots1)
  let s3 ← moulin_core.ntt.forward s2
  ok (deref_mut_back1 s3)

/-- [moulin_unaided::keygen::program::t_factors]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.t_factors_loop0.body
  (matrix : moulin_core.fips.Matrix) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some jc =>
    let i ← jc / moulin_core.params.PART_1
    let i1 ← jc % moulin_core.params.PART_1
    let v ← keygen.program.entry_slots matrix i i1
    let s := alloc.vec.Vec.deref v
    let entries1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        entries s
    ok (cont (iter1, entries1))

/-- [moulin_unaided::keygen::program::t_factors]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.t_factors_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : moulin_core.fips.Matrix)
  (entries : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, entries1) => keygen.program.t_factors_loop0.body matrix iter1
      entries1)
    (iter, entries)

/-- [moulin_unaided::keygen::program::t_factors]: loop body 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.t_factors_loop1.body
  (entries : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i =>
    let row ← i / placement.T_MASKS
    let mask ← i % placement.T_MASKS
    if mask < moulin_core.params.PART_1
    then
      let i1 ← moulin_core.params.PART_1 * 3#usize
      let i2 ← row % 2#usize
      let i3 ← i1 * i2
      let i4 ← i3 + mask
      let i5 ← moulin_core.ntt.N * i4
      let i6 ← row / 2#usize
      let «at» ← i5 + i6
      let step ← moulin_core.ntt.N * moulin_core.params.PART_1
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) entries «at»
      let i7 ← «at» + step
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) entries i7
      let i8 ← 2#usize * step
      let i9 ← «at» + i8
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) entries i9
      let factors1 ←
        alloc.vec.Vec.push factors (Array.make 3#usize [ f, f1, f2 ] : Array
          moulin_core.field.Fp 3#usize)
      ok (cont (iter1, factors1))
    else
      let i1 ← mask - moulin_core.params.PART_1
      let f ← moulin_mpc.mac.power i1
      let factors1 ← alloc.vec.Vec.push factors f
      ok (cont (iter1, factors1))

/-- [moulin_unaided::keygen::program::t_factors]: loop 1:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.t_factors_loop1
  (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec moulin_core.field.Fp)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => keygen.program.t_factors_loop1.body entries iter1
      factors1)
    (iter, factors)

/-- [moulin_unaided::keygen::program::t_factors]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.t_factors
  (matrix : moulin_core.fips.Matrix) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  let i ← moulin_core.fips.LEN_K
  let i1 ← i * moulin_core.params.PART_1
  let entries := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let i2 ← moulin_core.fips.LEN_K
  let i3 ← i2 / moulin_core.ntt.N
  let i4 ← i3 * moulin_core.params.PART_1
  let entries1 ←
    keygen.program.t_factors_loop0 { start := 0#usize, «end» := i4 } matrix
      entries
  let i5 ← placement.T_ROWS * placement.T_MASKS
  let factors := alloc.vec.Vec.with_capacity moulin_core.field.F3 i5
  let i6 ← placement.T_ROWS * placement.T_MASKS
  keygen.program.t_factors_loop1 { start := 0#usize, «end» := i6 } entries1
    factors

/-- [moulin_unaided::keygen::program::{moulin_unaided::keygen::program::AfterSeed}::claims]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.AfterSeed.claims
  (self : keygen.program.AfterSeed) (matrix : moulin_core.fips.Matrix)
  (weights : alloc.vec.Vec (Array Std.I16 1280#usize))
  (sums : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_mpc.mac.Opening)
  := do
  let s ←
    lift (Array.to_slice (Array.make 1#usize [ moulin_core.field.F3.ZERO ]))
  let bits ← moulin_mpc.mac.Rows.elements self.test_bits s
  let a := Array.repeat 1280#usize moulin_core.field.Fp.ZERO
  let s1 ← lift (Array.to_slice a)
  let conversion ← convert.claims self.conversion weights sums s1
  let v ← keygen.program.t_factors matrix
  let a1 := Array.repeat 512#usize moulin_core.field.F3.ZERO
  let s2 ← lift (Array.to_slice a1)
  let o ← moulin_mpc.mac.Rows.combine self.t v s2
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ bits, conversion, o ] :
      Array moulin_mpc.mac.Opening 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_unaided::keygen::program::t_values]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.t_values_loop.body
  (opened : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let row ← i / moulin_mpc.mac.KEYS
    let j ← i % moulin_mpc.mac.KEYS
    let f ← Slice.index_usize opened i
    let i1 ← row % 2#usize
    let i2 ← 3#usize * i1
    let i3 ← i2 + j
    let i4 ← moulin_core.ntt.N * i3
    let i5 ← row / 2#usize
    let i6 ← i4 + i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) slots i6
    let slots1 := index_mut_back f
    ok (cont (iter1, slots1))

/-- [moulin_unaided::keygen::program::t_values]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.t_values_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice moulin_core.field.Fp)
  (slots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, slots1) => keygen.program.t_values_loop.body opened iter1
      slots1)
    (iter, slots)

/-- [moulin_unaided::keygen::program::t_values]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.t_values
  (opened : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let i ← moulin_core.fips.LEN_K
  let slots ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let i1 ← moulin_core.fips.LEN_K
  let slots1 ←
    keygen.program.t_values_loop { start := 0#usize, «end» := i1 } opened slots
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots1)
  let s1 ← moulin_core.ntt.inverse_each s
  ok (deref_mut_back s1)

/-- [moulin_unaided::keygen::program::test_key]: loop body 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.keygen.program.test_key_loop.body
  (t : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some i =>
    if holds
    then
      let f ← Slice.index_usize t i
      let i1 ← moulin_core.field.Fp.value f
      let i2 ← lift (UScalar.cast .U64 moulin_core.field.Q)
      let i3 ← i2 <<< placement.QUOTIENT_BITS
      ok (cont (iter1, i1 < i3))
    else ok (cont (iter1, false))

/-- [moulin_unaided::keygen::program::test_key]: loop 0:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.keygen.program.test_key_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice moulin_core.field.Fp)
  (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => keygen.program.test_key_loop.body t iter1 holds1)
    (iter, holds)

/-- [moulin_unaided::keygen::program::test_key]:
    Source: 'moulin/unaided/src/keygen/program.rs' -/
def _root_.moulin_unaided.keygen.program.test_key
  (bits : Slice moulin_core.field.Fp) (t : Slice moulin_core.field.Fp) :
  Result (core.result.Result Unit moulin_mpc.error.Abort)
  := do
  let f ← Slice.index_usize bits 0#usize
  let b ←
    moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f moulin_core.field.Fp.ONE
  let holds : Bool ←
    if b
    then
      do
      let f1 ← Slice.index_usize bits 1#usize
      let b1 ←
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1
          moulin_core.field.Fp.ONE
      if b1
      then
        let f2 ← Slice.index_usize bits 2#usize
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f2
          moulin_core.field.Fp.ZERO
      else ok false
    else ok false
  let i := Slice.len t
  let holds1 ←
    keygen.program.test_key_loop { start := 0#usize, «end» := i } t holds
  moulin_mpc.error.check moulin_mpc.error.Abort.KeyRefused holds1

end moulin_unaided
