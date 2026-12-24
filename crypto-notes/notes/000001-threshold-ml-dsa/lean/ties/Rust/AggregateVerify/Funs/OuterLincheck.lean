-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OuterKeccakLayers
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterKeccakLayers
import Rust.AggregateVerify.Types.OuterLincheck
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::lincheck::carried_sum]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.carried_sum_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : Slice (outer.keccak_layers.Carried F)) (qb : Array F 8#usize)
  (ec : Array F 64#usize) (iter : core.ops.range.Range Std.Usize) (carr : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carr)
  | some n =>
    let c ← Slice.index_usize carried n
    match c.src with
    | outer.keccak_layers.Src.Col col =>
      let i ← lift (UScalar.cast .Usize col)
      if i < 64#usize
      then
        let i1 ← lift (UScalar.cast .Usize c.kind)
        let t ← Array.index_usize qb i1
        let t1 ← subfieldFeInst.coreopsarithMulInst.mul t c.cc
        let i2 ← lift (UScalar.cast .Usize col)
        let t2 ← Array.index_usize ec i2
        let t3 ← subfieldFeInst.coreopsarithMulInst.mul t1 t2
        let carr1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign carr t3
        ok (cont (iter1, carr1))
      else ok (cont (iter1, carr))
    | outer.keccak_layers.Src.Const _ => ok (cont (iter1, carr))

/-- [aggregate_verify::outer::lincheck::carried_sum]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.carried_sum_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (outer.keccak_layers.Carried F)) (qb : Array F 8#usize)
  (ec : Array F 64#usize) (carr : F) :
  Result F
  := do
  loop
    (fun (iter1, carr1) => outer.lincheck.carried_sum_loop.body subfieldFeInst
      carried qb ec iter1 carr1)
    (iter, carr)

/-- [aggregate_verify::outer::lincheck::carried_sum]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.carried_sum
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : Slice (outer.keccak_layers.Carried F)) (qb : Array F 8#usize)
  (ec : Array F 64#usize) :
  Result F
  := do
  let carr ← subfieldFeInst.ZERO
  let i := Slice.len carried
  outer.lincheck.carried_sum_loop subfieldFeInst
    { start := 0#usize, «end» := i } carried qb ec carr

/-- [aggregate_verify::outer::lincheck::lane_col]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.lane_col
  (kind : Std.U8) (l : Std.Usize) : Result (Option Std.Usize) := do
  match kind with
  | 0#uscalar =>
    if l < 16#usize
    then ok (some l)
    else if l = 23#usize
         then ok (some 22#usize)
         else ok none
  | 1#uscalar =>
    if l < 16#usize
    then ok (some l)
    else if l >= 17#usize
         then let i ← l - 1#usize
              ok (some i)
         else ok none
  | 4#uscalar => let i ← 24#usize + l
                 ok (some i)
  | 5#uscalar => let i ← 24#usize + l
                 ok (some i)
  | _ => ok none

/-- [aggregate_verify::outer::lincheck::lane_sum]: loop body 1:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.lane_sum_loop0_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (kinds : Slice Std.U8)
  (qb : Array F 8#usize) (ec : Array F 64#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (vl : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vl)
  | some n =>
    let i ← Slice.index_usize kinds n
    let o1 ← outer.lincheck.lane_col i l
    match o1 with
    | none => ok (cont (iter1, vl))
    | some c =>
      let i1 ← Slice.index_usize kinds n
      let i2 ← lift (UScalar.cast .Usize i1)
      let t ← Array.index_usize qb i2
      let t1 ← Array.index_usize ec c
      let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
      let vl1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign vl t2
      ok (cont (iter1, vl1))

/-- [aggregate_verify::outer::lincheck::lane_sum]: loop 1:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.lane_sum_loop0_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (kinds : Slice Std.U8)
  (qb : Array F 8#usize) (ec : Array F 64#usize) (l : Std.Usize) (vl : F) :
  Result F
  := do
  loop
    (fun (iter1, vl1) => outer.lincheck.lane_sum_loop0_loop0.body
      subfieldFeInst kinds qb ec l iter1 vl1)
    (iter, vl)

/-- [aggregate_verify::outer::lincheck::lane_sum]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.lane_sum_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (kinds : Slice Std.U8)
  (qb : Array F 8#usize) (ec : Array F 64#usize) (own : Array F 25#usize)
  (column : Array F 5#usize) (iter : core.ops.range.Range Std.Usize) 
  (lhs : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lhs)
  | some l =>
    let vl ← subfieldFeInst.ZERO
    let i := Slice.len kinds
    let vl1 ←
      outer.lincheck.lane_sum_loop0_loop0 subfieldFeInst
        { start := 0#usize, «end» := i } kinds qb ec l vl
    let t ← subfieldFeInst.ZERO
    let b ← subfieldFeInst.corecmpPartialEqInst.ne vl1 t
    if b
    then
      let t1 ← Array.index_usize own l
      let i1 ← l % 5#usize
      let t2 ← Array.index_usize column i1
      let t3 ← subfieldFeInst.coreopsarithAddInst.add t1 t2
      let t4 ← subfieldFeInst.coreopsarithMulInst.mul vl1 t3
      let lhs1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign lhs t4
      ok (cont (iter1, lhs1))
    else ok (cont (iter1, lhs))

/-- [aggregate_verify::outer::lincheck::lane_sum]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.lane_sum_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (kinds : Slice Std.U8)
  (qb : Array F 8#usize) (ec : Array F 64#usize) (own : Array F 25#usize)
  (column : Array F 5#usize) (lhs : F) :
  Result F
  := do
  loop
    (fun (iter1, lhs1) => outer.lincheck.lane_sum_loop0.body subfieldFeInst
      kinds qb ec own column iter1 lhs1)
    (iter, lhs)

/-- [aggregate_verify::outer::lincheck::lane_sum]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.lane_sum
  {F : Type} (subfieldFeInst : subfield.Fe F) (kinds : Slice Std.U8)
  (qb : Array F 8#usize) (ec : Array F 64#usize) (own : Array F 25#usize)
  (column : Array F 5#usize) :
  Result F
  := do
  let lhs ← subfieldFeInst.ZERO
  outer.lincheck.lane_sum_loop0 subfieldFeInst
    { start := 0#usize, «end» := 25#usize } kinds qb ec own column lhs

/-- [aggregate_verify::outer::lincheck::jf]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.jf
  {F : Type} (subfieldFeInst : subfield.Fe F) (rho_j : F) (j : Std.Usize) :
  Result F
  := do
  if j = 1#usize
  then ok rho_j
  else
    let t ← subfieldFeInst.ONE
    subfieldFeInst.coreopsarithAddInst.add t rho_j

/-- [aggregate_verify::outer::lincheck::class_banks]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.class_banks
  (sz : outer.keccak_layers.Sizes) (cls : Std.Usize) :
  Result (core.ops.range.Range Std.Usize)
  := do
  outer.keccak_layers.Sizes.class_banks sz cls

/-- [aggregate_verify::outer::lincheck::kind_weights]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.kind_weights_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (rho_b : Slice F) (rb : Slice F)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array F 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    F 2#usize))) (alloc.vec.Vec (Array F 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i =>
    let a ← Slice.index_usize rho_b i
    let b ← Slice.index_usize rb i
    let t ← subfieldFeInst.ONE
    let t1 ← subfieldFeInst.coreopsarithAddInst.add t a
    let t2 ← subfieldFeInst.ONE
    let t3 ← subfieldFeInst.coreopsarithAddInst.add t2 b
    let t4 ← subfieldFeInst.coreopsarithMulInst.mul t1 t3
    let t5 ← subfieldFeInst.coreopsarithMulInst.mul a b
    let factors1 ←
      alloc.vec.Vec.push factors (Array.make 2#usize [ t4, t5 ] : Array F
        2#usize)
    ok (cont (iter1, factors1))

/-- [aggregate_verify::outer::lincheck::kind_weights]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.kind_weights_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (rho_b : Slice F) (rb : Slice F)
  (factors : alloc.vec.Vec (Array F 2#usize)) :
  Result (alloc.vec.Vec (Array F 2#usize))
  := do
  loop
    (fun (iter1, factors1) => outer.lincheck.kind_weights_loop0.body
      subfieldFeInst rho_b rb iter1 factors1)
    (iter, factors)

/-- [aggregate_verify::outer::lincheck::kind_weights]: loop body 1:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.kind_weights_loop1.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (sz : outer.keccak_layers.Sizes)
  (factors : alloc.vec.Vec (Array F 2#usize))
  (iter : core.ops.range.Range Std.Usize) (bcls : Array F 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 4#usize))
    (Array F 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bcls)
  | some cls =>
    let r ← outer.lincheck.class_banks sz cls
    let s := alloc.vec.Vec.deref factors
    let t ← outer.keccak_layers.bank_sum subfieldFeInst r s
    let a ← Array.update bcls cls t
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::lincheck::kind_weights]: loop 1:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.kind_weights_loop1
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (sz : outer.keccak_layers.Sizes)
  (factors : alloc.vec.Vec (Array F 2#usize)) (bcls : Array F 4#usize) :
  Result (Array F 4#usize)
  := do
  loop
    (fun (iter1, bcls1) => outer.lincheck.kind_weights_loop1.body
      subfieldFeInst sz factors iter1 bcls1)
    (iter, bcls)

/-- [aggregate_verify::outer::lincheck::kind_weights]: loop body 2:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.kind_weights_loop2.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (rho_j : F)
  (bcls : Array F 4#usize) (iter : core.ops.range.Range Std.U8)
  (qb : Array F 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (Array F 8#usize))
    (Array F 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done qb)
  | some k =>
    let i ← outer.keccak_layers.kind_j k
    let t ← outer.lincheck.jf subfieldFeInst rho_j i
    let i1 ← outer.keccak_layers.kind_cls k
    let t1 ← Array.index_usize bcls i1
    let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
    let i2 ← lift (UScalar.cast .Usize k)
    let a ← Array.update qb i2 t2
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::lincheck::kind_weights]: loop 2:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.kind_weights_loop2
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.U8) (rho_j : F) (bcls : Array F 4#usize)
  (qb : Array F 8#usize) :
  Result (Array F 8#usize)
  := do
  loop
    (fun (iter1, qb1) => outer.lincheck.kind_weights_loop2.body subfieldFeInst
      rho_j bcls iter1 qb1)
    (iter, qb)

/-- [aggregate_verify::outer::lincheck::kind_weights]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.kind_weights
  {F : Type} (subfieldFeInst : subfield.Fe F) (sz : outer.keccak_layers.Sizes)
  (rho_j : F) (rho_b : Slice F) (rb : Slice F) :
  Result (Array F 8#usize)
  := do
  let i := Slice.len rho_b
  let i1 := Slice.len rb
  let n ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let factors := alloc.vec.Vec.with_capacity (Array F 2#usize) n
  let factors1 ←
    outer.lincheck.kind_weights_loop0 subfieldFeInst
      { start := 0#usize, «end» := n } rho_b rb factors
  let t ← subfieldFeInst.ZERO
  let bcls := Array.repeat 4#usize t
  let bcls1 ←
    outer.lincheck.kind_weights_loop1 subfieldFeInst
      { start := 0#usize, «end» := 4#usize } sz factors1 bcls
  let t1 ← subfieldFeInst.ZERO
  let qb := Array.repeat 8#usize t1
  outer.lincheck.kind_weights_loop2 subfieldFeInst
    { start := 0#u8, «end» := 8#u8 } rho_j bcls1 qb

/-- [aggregate_verify::outer::lincheck::read_slices]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.read_slices
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F) (tx : T1) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1)
  := do
  let (r, tx1) ← keccak_layersFrontTxInst.read_list tx 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let r1 ← base.check (i = 64#usize) base.Check.Length
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val, tx1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame base.Error) residual
      ok (r2, tx1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec F) (core.convert.FromSame base.Error) residual
    ok (r1, tx1)

/-- [aggregate_verify::outer::lincheck::column_round]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.column_round
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F) (tx : T1)
  (claim : F) :
  Result ((core.result.Result F base.Error) × T1 × F)
  := do
  let (r, tx1) ← keccak_layersFrontTxInst.read tx
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tx2) ← keccak_layersFrontTxInst.read tx1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tx3) ←
        outer.keccak_layers.round_chal subfieldFeInst keccak_layersFrontTxInst
          tx2 2#u32
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let t ← subfieldFeInst.coreopsarithAddInst.add claim val1
        let t1 ← subfieldFeInst.coreopsarithMulInst.mul val2 val1
        let t2 ← subfieldFeInst.coreopsarithAddInst.add t t1
        let t3 ← subfieldFeInst.coreopsarithMulInst.mul val2 t2
        let claim1 ← subfieldFeInst.coreopsarithAddInst.add val t3
        ok (core.result.Result.Ok val2, tx3, claim1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            F (core.convert.FromSame base.Error) residual
        ok (r3, tx3, claim)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          F (core.convert.FromSame base.Error) residual
      ok (r2, tx2, claim)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        F (core.convert.FromSame base.Error) residual
    ok (r1, tx1, claim)

/-- [aggregate_verify::outer::lincheck::column_rounds]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.column_rounds_loop.body
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F)
  (iter : core.ops.range.Range Std.Usize) (tx : T1) (claim : F)
  (r : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T1 × F ×
    (alloc.vec.Vec F)) ((core.result.Result (alloc.vec.Vec F) base.Error) × T1
    × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok r, tx, claim))
  | some _ =>
    let (r1, tx1, claim1) ←
      outer.lincheck.column_round subfieldFeInst keccak_layersFrontTxInst tx
        claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← alloc.vec.Vec.push r val
      ok (cont (iter1, tx1, claim1, r2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec F) (core.convert.FromSame base.Error) residual
      ok (done (r2, tx1, claim1))

/-- [aggregate_verify::outer::lincheck::column_rounds]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.column_rounds_loop
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F)
  (iter : core.ops.range.Range Std.Usize) (tx : T1) (claim : F)
  (r : alloc.vec.Vec F) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1 × F)
  := do
  loop
    (fun (iter1, tx1, claim1, r1) => outer.lincheck.column_rounds_loop.body
      subfieldFeInst keccak_layersFrontTxInst iter1 tx1 claim1 r1)
    (iter, tx, claim, r)

/-- [aggregate_verify::outer::lincheck::column_rounds]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.column_rounds
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F) (tx : T1)
  (claim : F) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec F) base.Error) × T1 × F)
  := do
  let r := alloc.vec.Vec.with_capacity F n
  outer.lincheck.column_rounds_loop subfieldFeInst keccak_layersFrontTxInst
    { start := 0#usize, «end» := n } tx claim r

/-- [aggregate_verify::outer::lincheck::add_constants]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.add_constants_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (sz : outer.keccak_layers.Sizes)
  (rho_j : F) (ck : Array F 8#usize)
  (factors : alloc.vec.Vec (Array F 2#usize))
  (iter : core.ops.range.Range Std.U8) (claim : F) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done claim)
  | some k =>
    let i ← lift (UScalar.cast .Usize k)
    let t ← Array.index_usize ck i
    let t1 ← subfieldFeInst.ZERO
    let b ← subfieldFeInst.corecmpPartialEqInst.ne t t1
    if b
    then
      let i1 ← outer.keccak_layers.kind_cls k
      let r ← outer.lincheck.class_banks sz i1
      let s := alloc.vec.Vec.deref factors
      let f ← outer.keccak_layers.bank_sum subfieldFeInst r s
      let i2 ← outer.keccak_layers.kind_j k
      let t2 ← outer.lincheck.jf subfieldFeInst rho_j i2
      let t3 ← subfieldFeInst.coreopsarithMulInst.mul t2 f
      let i3 ← lift (UScalar.cast .Usize k)
      let t4 ← Array.index_usize ck i3
      let t5 ← subfieldFeInst.coreopsarithMulInst.mul t3 t4
      let claim1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign claim t5
      ok (cont (iter1, claim1))
    else ok (cont (iter1, claim))

/-- [aggregate_verify::outer::lincheck::add_constants]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.add_constants_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.U8) (sz : outer.keccak_layers.Sizes)
  (rho_j : F) (ck : Array F 8#usize) (claim : F)
  (factors : alloc.vec.Vec (Array F 2#usize)) :
  Result F
  := do
  loop
    (fun (iter1, claim1) => outer.lincheck.add_constants_loop.body
      subfieldFeInst sz rho_j ck factors iter1 claim1)
    (iter, claim)

/-- [aggregate_verify::outer::lincheck::add_constants]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.add_constants
  {F : Type} (subfieldFeInst : subfield.Fe F) (sz : outer.keccak_layers.Sizes)
  (rho_j : F) (rho_b : Slice F) (ck : Array F 8#usize) (claim : F) :
  Result F
  := do
  let factors ← outer.keccak_layers.eq_factors subfieldFeInst rho_b
  outer.lincheck.add_constants_loop subfieldFeInst
    { start := 0#u8, «end» := 8#u8 } sz rho_j ck claim factors

/-- [aggregate_verify::outer::lincheck::constants]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.constants_loop.body
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (carried : Slice (outer.keccak_layers.Carried F)) (lam : Array F 64#usize)
  (iter : core.ops.range.Range Std.Usize) (ck : Array F 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 8#usize))
    (Array F 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ck)
  | some n =>
    let c ← Slice.index_usize carried n
    match c.src with
    | outer.keccak_layers.Src.Col _ => ok (cont (iter1, ck))
    | outer.keccak_layers.Src.Const w =>
      let i ← lift (UScalar.cast .Usize c.kind)
      let (t, index_mut_back) ← Array.index_mut_usize ck i
      let t1 ← outer.keccak_layers.lam_dot subfieldFeInst lam w
      let t2 ← subfieldFeInst.coreopsarithMulInst.mul c.cc t1
      let t3 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign t t2
      let a := index_mut_back t3
      ok (cont (iter1, a))

/-- [aggregate_verify::outer::lincheck::constants]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.constants_loop
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (outer.keccak_layers.Carried F)) (lam : Array F 64#usize)
  (ck : Array F 8#usize) :
  Result (Array F 8#usize)
  := do
  loop
    (fun (iter1, ck1) => outer.lincheck.constants_loop.body subfieldFeInst
      carried lam iter1 ck1)
    (iter, ck)

/-- [aggregate_verify::outer::lincheck::constants]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.constants
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize)
  (carried : Slice (outer.keccak_layers.Carried F)) :
  Result (Array F 8#usize)
  := do
  let lam ← outer.keccak_layers.lam_table subfieldFeInst rz
  let t ← subfieldFeInst.ZERO
  let ck := Array.repeat 8#usize t
  let i := Slice.len carried
  outer.lincheck.constants_loop subfieldFeInst { start := 0#usize, «end» := i }
    carried lam ck

/-- [aggregate_verify::outer::lincheck::corr]: loop body 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.corr_loop0.body
  {F : Type} (t : Slice F) (iter : core.ops.range.Range Std.Usize)
  (u : Array F 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 64#usize))
    (Array F 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some e =>
    let t1 ← Slice.index_usize t e
    let a ← Array.update u e t1
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::lincheck::corr]: loop 0:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.corr_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (t : Slice F)
  (u : Array F 64#usize) :
  Result (Array F 64#usize)
  := do
  loop
    (fun (iter1, u1) => outer.lincheck.corr_loop0.body t iter1 u1)
    (iter, u)

/-- [aggregate_verify::outer::lincheck::corr]: loop body 2:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.corr_loop1_loop0.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize)
  (u : Array F 64#usize) (k : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (next : Array F 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 64#usize))
    (Array F 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some e =>
    let t ← Array.index_usize u e
    let t1 ← Array.index_usize rz k
    let t2 ← Array.index_usize u e
    let i ← e + s
    let i1 ← i % 64#usize
    let t3 ← Array.index_usize u i1
    let t4 ← subfieldFeInst.coreopsarithAddInst.add t2 t3
    let t5 ← subfieldFeInst.coreopsarithMulInst.mul t1 t4
    let t6 ← subfieldFeInst.coreopsarithAddInst.add t t5
    let a ← Array.update next e t6
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::lincheck::corr]: loop 2:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.corr_loop1_loop0
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (rz : Array F 6#usize)
  (u : Array F 64#usize) (k : Std.Usize) (s : Std.Usize)
  (next : Array F 64#usize) :
  Result (Array F 64#usize)
  := do
  loop
    (fun (iter1, next1) => outer.lincheck.corr_loop1_loop0.body subfieldFeInst
      rz u k s iter1 next1)
    (iter, next)

/-- [aggregate_verify::outer::lincheck::corr]: loop body 1:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.corr_loop1.body
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize)
  (iter : core.ops.range.Range Std.Usize) (u : Array F 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 64#usize))
    (Array F 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some k =>
    let s ← 1#usize <<< k
    let t ← subfieldFeInst.ZERO
    let next := Array.repeat 64#usize t
    let next1 ←
      outer.lincheck.corr_loop1_loop0 subfieldFeInst
        { start := 0#usize, «end» := 64#usize } rz u k s next
    ok (cont (iter1, next1))

/-- [aggregate_verify::outer::lincheck::corr]: loop 1:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.corr_loop1
  {F : Type} (subfieldFeInst : subfield.Fe F)
  (iter : core.ops.range.Range Std.Usize) (rz : Array F 6#usize)
  (u : Array F 64#usize) :
  Result (Array F 64#usize)
  := do
  loop
    (fun (iter1, u1) => outer.lincheck.corr_loop1.body subfieldFeInst rz iter1
      u1)
    (iter, u)

/-- [aggregate_verify::outer::lincheck::corr]: loop body 3:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.lincheck.corr_loop2.body
  {F : Type} (u : Array F 64#usize) (iter : core.ops.range.Range Std.Usize)
  (r : Array F 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F 64#usize))
    (Array F 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some d =>
    let i ← 64#usize - d
    let i1 ← i % 64#usize
    let t ← Array.index_usize u i1
    let a ← Array.update r d t
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::lincheck::corr]: loop 3:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.lincheck.corr_loop2
  {F : Type} (iter : core.ops.range.Range Std.Usize) (u : Array F 64#usize)
  (r : Array F 64#usize) :
  Result (Array F 64#usize)
  := do
  loop
    (fun (iter1, r1) => outer.lincheck.corr_loop2.body u iter1 r1)
    (iter, r)

/-- [aggregate_verify::outer::lincheck::corr]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.corr
  {F : Type} (subfieldFeInst : subfield.Fe F) (rz : Array F 6#usize)
  (t : Slice F) :
  Result (Array F 64#usize)
  := do
  let t1 ← subfieldFeInst.ZERO
  let u := Array.repeat 64#usize t1
  let u1 ←
    outer.lincheck.corr_loop0 { start := 0#usize, «end» := 64#usize } t u
  let u2 ←
    outer.lincheck.corr_loop1 subfieldFeInst
      { start := 0#usize, «end» := 6#usize } rz u1
  let t2 ← subfieldFeInst.ZERO
  let r := Array.repeat 64#usize t2
  outer.lincheck.corr_loop2 { start := 0#usize, «end» := 64#usize } u2 r

/-- [aggregate_verify::outer::lincheck::bottom]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.bottom
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F) (tx : T1)
  (lay : base.Layout) (form : outer.keccak_layers.Form F) :
  Result ((core.result.Result (outer.lincheck.Front F) base.Error) × T1)
  := do
  let r ← outer.keccak_layers.Sizes.of lay
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let rho_u ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
        form.rho { «end» := val.lu }
    let rho_j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) form.rho
        val.lu
    let i ← val.lu + 1#usize
    let rho_b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F)
        form.rho { start := i }
    let s := alloc.vec.Vec.deref form.carried
    let ck ← outer.lincheck.constants subfieldFeInst form.rz s
    let claim ←
      outer.lincheck.add_constants subfieldFeInst val rho_j rho_b ck form.claim
    let i1 ← 6#usize + val.lf
    let (r1, tx1, claim1) ←
      outer.lincheck.column_rounds subfieldFeInst keccak_layersFrontTxInst tx
        claim i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let rc_ ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
          val1 { «end» := 6#usize }
      let rb ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F)
          val1 { start := 6#usize }
      let (r2, tx2) ←
        outer.lincheck.read_slices subfieldFeInst keccak_layersFrontTxInst tx1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let ec ← outer.keccak_layers.eq_array 64#usize subfieldFeInst rc_
        let qb ← outer.lincheck.kind_weights subfieldFeInst val rho_j rho_b rb
        let s1 := alloc.vec.Vec.deref val2
        let rr ← outer.lincheck.corr subfieldFeInst form.rz s1
        let (own, column) ←
          outer.keccak_layers.theta_terms subfieldFeInst form.gam rr
        let s2 ←
          lift (Array.to_slice (Array.make 4#usize [ 0#u8, 1#u8, 4#u8, 5#u8 ]))
        let lhs ← outer.lincheck.lane_sum subfieldFeInst s2 qb ec own column
        let t ← Array.index_usize rr 0#usize
        let s3 := alloc.vec.Vec.deref form.carried
        let t1 ← outer.lincheck.carried_sum subfieldFeInst s3 qb ec
        let t2 ← subfieldFeInst.coreopsarithMulInst.mul t t1
        let lhs1 ← subfieldFeInst.coreopsarithAddAssignInst.add_assign lhs t2
        let b ← subfieldFeInst.corecmpPartialEqInst.eq lhs1 claim1
        let r3 ← base.check b base.Check.Lincheck
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 ← val.lu + 6#usize
          let i3 ← i2 + val.lb
          let pt := alloc.vec.Vec.with_capacity F i3
          let pt1 ←
            alloc.vec.Vec.extend_from_slice
              subfieldFeInst.coremarkerCopyInst.cloneInst pt rho_u
          let pt2 ←
            alloc.vec.Vec.extend_from_slice
              subfieldFeInst.coremarkerCopyInst.cloneInst pt1 rc_
          let pt3 ←
            alloc.vec.Vec.extend_from_slice
              subfieldFeInst.coremarkerCopyInst.cloneInst pt2 rb
          let i4 ← val.lu + 6#usize
          let i5 ← i4 + val.lb
          let t3 ← subfieldFeInst.ZERO
          let pt4 ←
            alloc.vec.Vec.resize subfieldFeInst.coremarkerCopyInst.cloneInst
              pt3 i5 t3
          ok (core.result.Result.Ok { rho := pt4, slices := val2 }, tx2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (outer.lincheck.Front F) (core.convert.FromSame base.Error)
              residual
          ok (r4, tx2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (outer.lincheck.Front F) (core.convert.FromSame base.Error)
            residual
        ok (r3, tx2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (outer.lincheck.Front F) (core.convert.FromSame base.Error) residual
      ok (r2, tx1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (outer.lincheck.Front F) (core.convert.FromSame base.Error) residual
    ok (r1, tx)

/-- [aggregate_verify::outer::lincheck::front]:
    Source: 'aggregate/verify/src/outer/lincheck.rs' -/
def _root_.aggregate_verify.outer.lincheck.front
  {F : Type} {T1 : Type} (subfieldFeInst : subfield.Fe F)
  (keccak_layersFrontTxInst : outer.keccak_layers.FrontTx T1 F) (tx : T1)
  (lay : base.Layout) :
  Result ((core.result.Result (outer.lincheck.Front F) base.Error) × T1)
  := do
  let (r, tx1) ←
    outer.keccak_layers.layers subfieldFeInst keccak_layersFrontTxInst tx lay
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    outer.lincheck.bottom subfieldFeInst keccak_layersFrontTxInst tx1 lay val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (outer.lincheck.Front F) (core.convert.FromSame base.Error) residual
    ok (r1, tx1)

end aggregate_verify
