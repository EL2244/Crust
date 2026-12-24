-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.TableEval
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::eval::add_weighed]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_weighed_loop.body
  {D : Std.Usize} {N : Std.Usize} (g : Array (field.Wide D) N)
  (tb : Array (table.eval.Tables D) N) (ty : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (kappa : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.Wide D)
    N)) (Array (field.Wide D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some k =>
    let (w, index_mut_back) ← Array.index_mut_usize kappa k
    let w1 ← Array.index_usize g k
    let e ← field.Wide.reduce w1
    let t ← Array.index_usize tb k
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E D))
        t.ty_eq ty
    let w2 ← field.Wide.add_mul w e e1
    let a := index_mut_back w2
    ok (cont (iter1, a))

/-- [aggregate_verify::table::eval::add_weighed]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_weighed_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (kappa : Array (field.Wide D) N) (g : Array (field.Wide D) N)
  (tb : Array (table.eval.Tables D) N) (ty : Std.Usize) :
  Result (Array (field.Wide D) N)
  := do
  loop
    (fun (iter1, kappa1) => table.eval.add_weighed_loop.body g tb ty iter1
      kappa1)
    (iter, kappa)

/-- [aggregate_verify::table::eval::add_weighed]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[reducible]
def _root_.aggregate_verify.table.eval.add_weighed
  {D : Std.Usize} {N : Std.Usize} (kappa : Array (field.Wide D) N)
  (g : Array (field.Wide D) N) (tb : Array (table.eval.Tables D) N)
  (ty : Std.Usize) :
  Result (Array (field.Wide D) N)
  := do
  table.eval.add_weighed_loop { start := 0#usize, «end» := N } kappa g tb ty

/-- [aggregate_verify::table::eval::add_pairs]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_pairs_loop.body
  {D : Std.Usize} (h : Slice (field.E D)) (c : Slice (field.E D))
  (x0 : Std.Usize) (sx : Std.Usize) (y0 : Std.Usize) (sy : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (acc : field.Wide D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Wide D))
    (field.Wide D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← sx * i
    let i2 ← x0 + i1
    let e ← Slice.index_usize h i2
    let i3 ← sy * i
    let i4 ← y0 + i3
    let e1 ← Slice.index_usize c i4
    let acc1 ← field.Wide.add_mul acc e e1
    ok (cont (iter1, acc1))

/-- [aggregate_verify::table::eval::add_pairs]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_pairs_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (acc : field.Wide D)
  (h : Slice (field.E D)) (c : Slice (field.E D)) (x0 : Std.Usize)
  (sx : Std.Usize) (y0 : Std.Usize) (sy : Std.Usize) :
  Result (field.Wide D)
  := do
  loop
    (fun (iter1, acc1) => table.eval.add_pairs_loop.body h c x0 sx y0 sy iter1
      acc1)
    (iter, acc)

/-- [aggregate_verify::table::eval::add_pairs]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.add_pairs
  {D : Std.Usize} (acc : field.Wide D) (h : Slice (field.E D))
  (c : Slice (field.E D)) (a : Array Std.Usize 4#usize) (n : Std.Usize) :
  Result (field.Wide D)
  := do
  let x0 ← Array.index_usize a 0#usize
  let sx ← Array.index_usize a 1#usize
  let y0 ← Array.index_usize a 2#usize
  let sy ← Array.index_usize a 3#usize
  table.eval.add_pairs_loop { start := 0#usize, «end» := n } acc h c x0 sx y0
    sy

/-- [aggregate_verify::table::eval::strided_sum]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.strided_sum_loop.body
  {D : Std.Usize} (t : Slice (field.E D)) (x0 : Std.Usize) (sx : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : field.E D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E D)) (field.E
    D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← sx * i
    let i2 ← x0 + i1
    let e ← Slice.index_usize t i2
    let s1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign s e
    ok (cont (iter1, s1))

/-- [aggregate_verify::table::eval::strided_sum]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.strided_sum_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (t : Slice (field.E D)) (x0 : Std.Usize) (sx : Std.Usize) (s : field.E D) :
  Result (field.E D)
  := do
  loop
    (fun (iter1, s1) => table.eval.strided_sum_loop.body t x0 sx iter1 s1)
    (iter, s)

/-- [aggregate_verify::table::eval::strided_sum]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.strided_sum
  {D : Std.Usize} (t : Slice (field.E D)) (x0 : Std.Usize) (sx : Std.Usize)
  (n : Std.Usize) :
  Result (field.E D)
  := do
  let s ← field.E.ZERO D
  table.eval.strided_sum_loop { start := 0#usize, «end» := n } t x0 sx s

/-- [aggregate_verify::table::eval::add_run_at]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.add_run_at
  {D : Std.Usize} (acc : field.Wide D) (h : Slice (field.E D))
  (c : Slice (field.E D)) (r : table.terms.Run) :
  Result (field.Wide D)
  := do
  let x0 ← lift (UScalar.cast .Usize r.r0)
  let y0 ← lift (UScalar.cast .Usize r.c0)
  let sx ← lift (UScalar.cast .Usize r.sr)
  let sy ← lift (UScalar.cast .Usize r.sc)
  let n ← lift (UScalar.cast .Usize r.len)
  if n = 1#usize
  then
    let e ← Slice.index_usize h x0
    let e1 ← Slice.index_usize c y0
    field.Wide.add_mul acc e e1
  else
    if sy = 0#usize
    then
      let e ← table.eval.strided_sum h x0 sx n
      let e1 ← Slice.index_usize c y0
      field.Wide.add_mul acc e e1
    else
      if sx = 0#usize
      then
        let e ← Slice.index_usize h x0
        let e1 ← table.eval.strided_sum c y0 sy n
        field.Wide.add_mul acc e e1
      else
        if sx = 1#usize
        then
          if sy = 1#usize
          then
            let i ← x0 + n
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice (field.E D)) h
                { start := x0, «end» := i }
            let i1 ← y0 + n
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice (field.E D)) c
                { start := y0, «end» := i1 }
            let e ← field.E.dot s s1
            field.Wide.add_e acc e
          else
            table.eval.add_pairs acc h c
              (Array.make 4#usize [ x0, sx, y0, sy ]) n
        else
          table.eval.add_pairs acc h c (Array.make 4#usize [ x0, sx, y0, sy ])
            n

/-- [aggregate_verify::table::eval::inside]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.inside
  (s : Std.U64) (o : Std.U64) (n : Std.U64) (len : Std.Usize) :
  Result Bool
  := do
  let i ← lift (core.num.U64.wrapping_sub n 1#u64)
  let o1 ← lift (U64.checked_mul s i)
  match o1 with
  | none => ok false
  | some x =>
    let o2 ← lift (U64.checked_add x o)
    match o2 with
    | none => ok false
    | some last =>
      if n >= 1#u64
      then let i1 ← lift (UScalar.cast .U64 len)
           ok (last < i1)
      else ok false

/-- [aggregate_verify::table::eval::add_run]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_run_loop.body
  {D : Std.Usize} {N : Std.Usize} (tb : Array (table.eval.Tables D) N)
  (kr : Std.Usize) (i : Std.U64) (i1 : Std.U64) (i2 : Std.U64) (i3 : Std.U64)
  (i4 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (acc : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.Wide D)
    N)) (Array (field.Wide D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some k =>
    let (w, index_mut_back) ← Array.index_mut_usize acc k
    let t ← Array.index_usize tb k
    let v ← Array.index_usize t.row_hi kr
    let s := alloc.vec.Vec.deref v
    let t1 ← Array.index_usize tb k
    let s1 := alloc.vec.Vec.deref t1.col_hi
    let w1 ←
      table.eval.add_run_at w s s1
        { r0 := i, sr := i1, c0 := i2, sc := i3, len := i4 }
    let a := index_mut_back w1
    ok (cont (iter1, a))

/-- [aggregate_verify::table::eval::add_run]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_run_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (acc : Array (field.Wide D) N) (tb : Array (table.eval.Tables D) N)
  (kr : Std.Usize) (i : Std.U64) (i1 : Std.U64) (i2 : Std.U64) (i3 : Std.U64)
  (i4 : Std.U64) :
  Result (Array (field.Wide D) N)
  := do
  loop
    (fun (iter1, acc1) => table.eval.add_run_loop.body tb kr i i1 i2 i3 i4
      iter1 acc1)
    (iter, acc)

/-- [aggregate_verify::table::eval::add_run]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.add_run
  {D : Std.Usize} {N : Std.Usize} (acc : Array (field.Wide D) N)
  (tb : Array (table.eval.Tables D) N) (kr : Std.Usize) (r : table.terms.Run) :
  Result ((core.result.Result Unit base.Error) × (Array (field.Wide D) N))
  := do
  let t ← Array.index_usize tb 0#usize
  let v ← Array.index_usize t.row_hi kr
  let i := alloc.vec.Vec.len v
  let b ← table.eval.inside r.sr r.r0 r.len i
  if b
  then
    let t1 ← Array.index_usize tb 0#usize
    let i1 := alloc.vec.Vec.len t1.col_hi
    let b1 ← table.eval.inside r.sc r.c0 r.len i1
    if b1
    then
      let acc1 ←
        table.eval.add_run_loop { start := 0#usize, «end» := N } acc tb kr 
          r.r0 r.sr r.c0 r.sc r.len
      ok (core.result.Result.Ok (), acc1)
    else ok (core.result.Result.Err base.Error.Encoding, acc)
  else ok (core.result.Result.Err base.Error.Encoding, acc)

/-- [aggregate_verify::table::eval::add_term]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_term_loop.body
  {D : Std.Usize} {N : Std.Usize} (e : field.E D)
  (one : Array (field.Wide D) N) (iter : core.ops.range.Range Std.Usize)
  (g : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.Wide D)
    N)) (Array (field.Wide D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some k =>
    let (w, index_mut_back) ← Array.index_mut_usize g k
    let w1 ← Array.index_usize one k
    let e1 ← field.Wide.reduce w1
    let e2 ← field.E.Insts.CoreOpsArithMulEE.mul e1 e
    let w2 ← field.Wide.add_e w e2
    let a := index_mut_back w2
    ok (cont (iter1, a))

/-- [aggregate_verify::table::eval::add_term]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_term_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (g : Array (field.Wide D) N) (e : field.E D) (one : Array (field.Wide D) N) :
  Result (Array (field.Wide D) N)
  := do
  loop
    (fun (iter1, g1) => table.eval.add_term_loop.body e one iter1 g1)
    (iter, g)

/-- [aggregate_verify::table::eval::add_term]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.add_term
  {D : Std.Usize} {N : Std.Usize} (g : Array (field.Wide D) N)
  (tb : Array (table.eval.Tables D) N) (kr : Std.Usize)
  (t : table.terms.Term D) :
  Result ((core.result.Result Unit base.Error) × (Array (field.Wide D) N))
  := do
  let e ← field.E.ONE D
  let b ← field.E.Insts.CoreCmpPartialEqE.eq t.coef e
  if b
  then table.eval.add_run g tb kr t.run
  else
    let w ← field.Wide.zero D
    let one := Array.repeat N w
    let (r, one1) ← table.eval.add_run one tb kr t.run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let g1 ←
        table.eval.add_term_loop { start := 0#usize, «end» := N } g t.coef one1
      ok (core.result.Result.Ok (), g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual
      ok (r1, g)

/-- [aggregate_verify::table::eval::stretch]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.stretch_loop.body
  {D : Std.Usize} {N : Std.Usize} (ts : Slice (table.terms.Term D))
  (tb : Array (table.eval.Tables D) N) (kr : Std.Usize) (ty : Std.U32)
  (tpl : Std.U32) (g : Array (field.Wide D) N) (j : Std.Usize) :
  Result (ControlFlow ((Array (field.Wide D) N) × Std.Usize)
    (core.result.Result ((Array (field.Wide D) N) × Std.Usize) base.Error))
  := do
  let i := Slice.len ts
  if j < i
  then
    let t ← Slice.index_usize ts j
    if t.ty = ty
    then
      let t1 ← Slice.index_usize ts j
      if t1.tpl = tpl
      then
        let t2 ← Slice.index_usize ts j
        let (r, g1) ← table.eval.add_term g tb kr t2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let j1 ← j + 1#usize
          ok (cont (g1, j1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array (field.Wide D) N) × Std.Usize) (core.convert.FromSame
              base.Error) residual
          ok (done r1)
      else ok (done (core.result.Result.Ok (g, j)))
    else ok (done (core.result.Result.Ok (g, j)))
  else ok (done (core.result.Result.Ok (g, j)))

/-- [aggregate_verify::table::eval::stretch]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.stretch_loop
  {D : Std.Usize} {N : Std.Usize} (ts : Slice (table.terms.Term D))
  (tb : Array (table.eval.Tables D) N) (kr : Std.Usize) (ty : Std.U32)
  (tpl : Std.U32) (g : Array (field.Wide D) N) (j : Std.Usize) :
  Result (core.result.Result ((Array (field.Wide D) N) × Std.Usize) base.Error)
  := do
  loop
    (fun (g1, j1) => table.eval.stretch_loop.body ts tb kr ty tpl g1 j1)
    (g, j)

/-- [aggregate_verify::table::eval::stretch]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.stretch
  {D : Std.Usize} {N : Std.Usize} (ts : Slice (table.terms.Term D))
  (i : Std.Usize) (tb : Array (table.eval.Tables D) N) (kr : Std.Usize) :
  Result (core.result.Result ((Array (field.Wide D) N) × Std.Usize) base.Error)
  := do
  let t ← Slice.index_usize ts i
  let t1 ← Slice.index_usize ts i
  let w ← field.Wide.zero D
  let g := Array.repeat N w
  table.eval.stretch_loop ts tb kr t.ty t1.tpl g i

/-- [aggregate_verify::table::eval::row_table]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.row_table
  (rb : Std.U32) : Result (core.result.Result Std.Usize base.Error) := do
  match rb with
  | 5#uscalar => ok (core.result.Result.Ok 0#usize)
  | 6#uscalar => ok (core.result.Result.Ok 1#usize)
  | _ => ok (core.result.Result.Err base.Error.Encoding)

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::kappas]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.Terms.kappas_loop.body
  {D : Std.Usize} {N : Std.Usize} (v : alloc.vec.Vec (table.terms.Template D))
  (tb : Array (table.eval.Tables D) N)
  (ts : alloc.vec.Vec (table.terms.Term D))
  (kappa : alloc.vec.Vec (Array (field.Wide D) N)) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array (field.Wide D) N)) × Std.Usize)
    (core.result.Result (alloc.vec.Vec (Array (field.Wide D) N)) base.Error))
  := do
  let i1 := alloc.vec.Vec.len ts
  if i < i1
  then
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term D)) ts i
    let ty ← lift (UScalar.cast .Usize t.ty)
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term D)) ts i
    let tpl ← lift (UScalar.cast .Usize t1.tpl)
    let s := alloc.vec.Vec.deref v
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Template D)) s tpl
    let r ← core.option.Option.ok_or o base.Error.Encoding
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref ts
      let r1 ← table.eval.row_table val.rb
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← table.eval.stretch s1 i tb val1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (g, j) := val2
          let t2 ← Array.index_usize tb 0#usize
          let i2 := alloc.vec.Vec.len t2.ty_eq
          if ty >= i2
          then ok (done (core.result.Result.Err base.Error.Encoding))
          else
            let (a, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Array (field.Wide D) N)) kappa tpl
            let a1 ← table.eval.add_weighed a g tb ty
            let kappa1 := index_mut_back a1
            ok (cont (kappa1, j))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (Array (field.Wide D) N)) (core.convert.FromSame
              base.Error) residual
          ok (done r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Array (field.Wide D) N)) (core.convert.FromSame
            base.Error) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array (field.Wide D) N)) (core.convert.FromSame
          base.Error) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok kappa))

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::kappas]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.Terms.kappas_loop
  {D : Std.Usize} {N : Std.Usize} (v : alloc.vec.Vec (table.terms.Template D))
  (tb : Array (table.eval.Tables D) N)
  (kappa : alloc.vec.Vec (Array (field.Wide D) N))
  (ts : alloc.vec.Vec (table.terms.Term D)) (i : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Array (field.Wide D) N))
    base.Error)
  := do
  loop
    (fun (kappa1, i1) => table.eval.Terms.kappas_loop.body v tb ts kappa1 i1)
    (kappa, i)

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::kappas]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.Terms.kappas
  {D : Std.Usize} {N : Std.Usize} (self : table.terms.Terms D)
  (tb : Array (table.eval.Tables D) N) :
  Result (core.result.Result (alloc.vec.Vec (Array (field.Wide D) N))
    base.Error)
  := do
  let w ← field.Wide.zero D
  let a := Array.repeat N w
  let i := alloc.vec.Vec.len self.templates
  let kappa ←
    alloc.vec.from_elem (core.clone.CloneArray N
      (field.Wide.Insts.CoreCloneClone D)) a i
  table.eval.Terms.kappas_loop self.templates tb kappa self.terms 0#usize

/-- [aggregate_verify::table::eval::reduced]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.reduced_loop.body
  {D : Std.Usize} {N : Std.Usize} (w : Array (field.Wide D) N)
  (iter : core.ops.range.Range Std.Usize) (v : Array (field.E D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E D)
    N)) (Array (field.E D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let w1 ← Array.index_usize w k
    let e ← field.Wide.reduce w1
    let a ← Array.update v k e
    ok (cont (iter1, a))

/-- [aggregate_verify::table::eval::reduced]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.reduced_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (w : Array (field.Wide D) N) (v : Array (field.E D) N) :
  Result (Array (field.E D) N)
  := do
  loop
    (fun (iter1, v1) => table.eval.reduced_loop.body w iter1 v1)
    (iter, v)

/-- [aggregate_verify::table::eval::reduced]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.reduced
  {D : Std.Usize} {N : Std.Usize} (w : Array (field.Wide D) N) :
  Result (Array (field.E D) N)
  := do
  let e ← field.E.ZERO D
  let v := Array.repeat N e
  table.eval.reduced_loop { start := 0#usize, «end» := N } w v

/-- [aggregate_verify::table::eval::add_elements]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_elements_loop.body
  {D : Std.Usize} {N : Std.Usize} (e : Array (field.E D) N)
  (iter : core.ops.range.Range Std.Usize) (acc : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.Wide D)
    N)) (Array (field.Wide D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some k =>
    let (w, index_mut_back) ← Array.index_mut_usize acc k
    let e1 ← Array.index_usize e k
    let w1 ← field.Wide.add_e w e1
    let a := index_mut_back w1
    ok (cont (iter1, a))

/-- [aggregate_verify::table::eval::add_elements]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_elements_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (acc : Array (field.Wide D) N) (e : Array (field.E D) N) :
  Result (Array (field.Wide D) N)
  := do
  loop
    (fun (iter1, acc1) => table.eval.add_elements_loop.body e iter1 acc1)
    (iter, acc)

/-- [aggregate_verify::table::eval::add_elements]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[reducible]
def _root_.aggregate_verify.table.eval.add_elements
  {D : Std.Usize} {N : Std.Usize} (acc : Array (field.Wide D) N)
  (e : Array (field.E D) N) :
  Result (Array (field.Wide D) N)
  := do
  table.eval.add_elements_loop { start := 0#usize, «end» := N } acc e

/-- [aggregate_verify::table::eval::add_entry_at]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.add_entry_at
  {D : Std.Usize} (add : field.E D) (w : field.Wide D) (x : field.E D)
  (e : field.E D) (one : Bool) (word : Bool) :
  Result ((field.E D) × (field.Wide D))
  := do
  if one
  then
    let add1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign add x
    ok (add1, w)
  else
    if word
    then
      let i ← Array.index_usize e 0#usize
      let w1 ← field.Wide.add_mul_k w x i
      ok (add, w1)
    else let w1 ← field.Wide.add_mul w x e
         ok (add, w1)

/-- [aggregate_verify::table::eval::is_word::{impl core::ops::function::FnMut<(&'_ u64,), bool> for aggregate_verify::table::eval::is_word::{closure}<D>}::call_mut]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.is_word.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  {D : Std.Usize} (c : table.eval.is_word.closure D) (tupled_args : Std.U64) :
  Result (Bool × (table.eval.is_word.closure D))
  := do
  ok (decide (tupled_args = 0#u64), c)

/-- [aggregate_verify::table::eval::is_word::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for aggregate_verify::table::eval::is_word::{closure}<D>}::call_once]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.is_word.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  {D : Std.Usize} (c : table.eval.is_word.closure D) (i : Std.U64) :
  Result Bool
  := do
  let (b, _) ←
    table.eval.is_word.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
      c i
  ok b

/-- Trait implementation: [aggregate_verify::table::eval::is_word::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for aggregate_verify::table::eval::is_word::{closure}<D>}]
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[reducible]
def _root_.aggregate_verify.table.eval.is_word.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool (D
  : Std.Usize) : core.ops.function.FnOnce (table.eval.is_word.closure D)
  Std.U64 Bool := {
  call_once :=
    table.eval.is_word.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [aggregate_verify::table::eval::is_word::{impl core::ops::function::FnMut<(&'_ u64,), bool> for aggregate_verify::table::eval::is_word::{closure}<D>}]
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[reducible]
def _root_.aggregate_verify.table.eval.is_word.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool (D
  : Std.Usize) : core.ops.function.FnMut (table.eval.is_word.closure D) Std.U64
  Bool := {
  FnOnceInst :=
    table.eval.is_word.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool D
  call_mut :=
    table.eval.is_word.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [aggregate_verify::table::eval::is_word]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.is_word {D : Std.Usize} (e : field.E D) : Result Bool := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) e
      { start := 1#usize }
  let i ← core.slice.Slice.iter s
  let (b, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
      (table.eval.is_word.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      D) i ()
  ok b

/-- [aggregate_verify::table::eval::add_entry]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_entry_loop.body
  {D : Std.Usize} {N : Std.Usize} (tb : Array (table.eval.Tables D) N)
  (k0 : Std.Usize) (i : Std.Usize) (e : field.E D) (one : Bool) (word : Bool)
  (iter : core.ops.range.Range Std.Usize) (add : Array (field.E D) N)
  (w : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E D) N)
    × (Array (field.Wide D) N)) ((Array (field.E D) N) × (Array (field.Wide D)
    N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (add, w))
  | some k =>
    let (e1, index_mut_back) ← Array.index_mut_usize add k
    let (w1, index_mut_back1) ← Array.index_mut_usize w k
    let t ← Array.index_usize tb k
    let v ← Array.index_usize t.outer k0
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E D)) v
        i
    let (e3, w2) ← table.eval.add_entry_at e1 w1 e2 e one word
    let a := index_mut_back1 w2
    let a1 := index_mut_back e3
    ok (cont (iter1, a1, a))

/-- [aggregate_verify::table::eval::add_entry]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_entry_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (add : Array (field.E D) N) (w : Array (field.Wide D) N)
  (tb : Array (table.eval.Tables D) N) (k0 : Std.Usize) (i : Std.Usize)
  (e : field.E D) (one : Bool) (word : Bool) :
  Result ((Array (field.E D) N) × (Array (field.Wide D) N))
  := do
  loop
    (fun (iter1, add1, w1) => table.eval.add_entry_loop.body tb k0 i e one word
      iter1 add1 w1)
    (iter, add, w)

/-- [aggregate_verify::table::eval::add_entry]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.add_entry
  {D : Std.Usize} {N : Std.Usize} (add : Array (field.E D) N)
  (w : Array (field.Wide D) N) (tb : Array (table.eval.Tables D) N)
  (k0 : Std.Usize) (i : Std.Usize) (e : field.E D) :
  Result ((Array (field.E D) N) × (Array (field.Wide D) N))
  := do
  let e1 ← field.E.ONE D
  let one ← field.E.Insts.CoreCmpPartialEqE.eq e e1
  let word ← table.eval.is_word e
  table.eval.add_entry_loop { start := 0#usize, «end» := N } add w tb k0 i e
    one word

/-- [aggregate_verify::table::eval::template_value]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.template_value_loop.body
  {D : Std.Usize} {N : Std.Usize} (rb : Std.U32)
  (v : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  (tb : Array (table.eval.Tables D) N) (k0 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (add : Array (field.E D) N)
  (w : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E D) N)
    × (Array (field.Wide D) N)) (core.result.Result (Array (field.E D) N)
    base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let w1 ← table.eval.add_elements w add
    let a ← table.eval.reduced w1
    ok (done (core.result.Result.Ok a))
  | some j =>
    let (s, r, c, e) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.U8 × Std.U8 × (field.E D))) v j
    let i ← lift (UScalar.cast .U32 r)
    let i1 ← 1#u32 <<< rb
    if i >= i1
    then ok (done (core.result.Result.Err base.Error.Encoding))
    else
      if c >= 64#u8
      then ok (done (core.result.Result.Err base.Error.Encoding))
      else
        let i2 ← lift (UScalar.cast .Usize s)
        let i3 ← i2 <<< rb
        let i4 ← lift (UScalar.cast .Usize r)
        let i5 ← i3 + i4
        let i6 ← i5 <<< 6#i32
        let i7 ← lift (UScalar.cast .Usize c)
        let i8 ← i6 + i7
        let t ← Array.index_usize tb 0#usize
        let v1 ← Array.index_usize t.outer k0
        let i9 := alloc.vec.Vec.len v1
        if i8 >= i9
        then ok (done (core.result.Result.Err base.Error.Encoding))
        else
          let (add1, w1) ← table.eval.add_entry add w tb k0 i8 e
          ok (cont (iter1, add1, w1))

/-- [aggregate_verify::table::eval::template_value]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.template_value_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (rb : Std.U32) (v : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  (tb : Array (table.eval.Tables D) N) (k0 : Std.Usize)
  (add : Array (field.E D) N) (w : Array (field.Wide D) N) :
  Result (core.result.Result (Array (field.E D) N) base.Error)
  := do
  loop
    (fun (iter1, add1, w1) => table.eval.template_value_loop.body rb v tb k0
      iter1 add1 w1)
    (iter, add, w)

/-- [aggregate_verify::table::eval::template_value]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.template_value
  {D : Std.Usize} {N : Std.Usize} (tp : table.terms.Template D)
  (tb : Array (table.eval.Tables D) N) :
  Result (core.result.Result (Array (field.E D) N) base.Error)
  := do
  let r ← table.eval.row_table tp.rb
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let e ← field.E.ZERO D
    let add := Array.repeat N e
    let w ← field.Wide.zero D
    let w1 := Array.repeat N w
    let i := alloc.vec.Vec.len tp.entries
    table.eval.template_value_loop { start := 0#usize, «end» := i } tp.rb
      tp.entries tb val add w1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array (field.E D) N) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::template_values]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.Terms.template_values_loop.body
  {D : Std.Usize} {N : Std.Usize} (v : alloc.vec.Vec (table.terms.Template D))
  (tb : Array (table.eval.Tables D) N) (iter : core.ops.range.Range Std.Usize)
  (tval : alloc.vec.Vec (Array (field.E D) N)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (field.E D) N))) (core.result.Result (alloc.vec.Vec (Array (field.E D) N))
    base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok tval))
  | some t =>
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Template D)) v t
    let r ← table.eval.template_value t1 tb
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let tval1 ← alloc.vec.Vec.push tval val
      ok (cont (iter1, tval1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array (field.E D) N)) (core.convert.FromSame
          base.Error) residual
      ok (done r1)

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::template_values]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.Terms.template_values_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (table.terms.Template D))
  (tb : Array (table.eval.Tables D) N)
  (tval : alloc.vec.Vec (Array (field.E D) N)) :
  Result (core.result.Result (alloc.vec.Vec (Array (field.E D) N)) base.Error)
  := do
  loop
    (fun (iter1, tval1) => table.eval.Terms.template_values_loop.body v tb
      iter1 tval1)
    (iter, tval)

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::template_values]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.Terms.template_values
  {D : Std.Usize} {N : Std.Usize} (self : table.terms.Terms D)
  (tb : Array (table.eval.Tables D) N) :
  Result (core.result.Result (alloc.vec.Vec (Array (field.E D) N)) base.Error)
  := do
  let i := alloc.vec.Vec.len self.templates
  let tval := alloc.vec.Vec.with_capacity (Array (field.E D) N) i
  let i1 := alloc.vec.Vec.len self.templates
  table.eval.Terms.template_values_loop { start := 0#usize, «end» := i1 }
    self.templates tb tval

/-- [aggregate_verify::table::eval::add_products]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.add_products_loop.body
  {D : Std.Usize} {N : Std.Usize} (kappa : Array (field.Wide D) N)
  (v : Array (field.E D) N) (iter : core.ops.range.Range Std.Usize)
  (acc : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.Wide D)
    N)) (Array (field.Wide D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some k =>
    let (w, index_mut_back) ← Array.index_mut_usize acc k
    let w1 ← Array.index_usize kappa k
    let e ← field.Wide.reduce w1
    let e1 ← Array.index_usize v k
    let w2 ← field.Wide.add_mul w e e1
    let a := index_mut_back w2
    ok (cont (iter1, a))

/-- [aggregate_verify::table::eval::add_products]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.add_products_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (acc : Array (field.Wide D) N) (kappa : Array (field.Wide D) N)
  (v : Array (field.E D) N) :
  Result (Array (field.Wide D) N)
  := do
  loop
    (fun (iter1, acc1) => table.eval.add_products_loop.body kappa v iter1 acc1)
    (iter, acc)

/-- [aggregate_verify::table::eval::add_products]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[reducible]
def _root_.aggregate_verify.table.eval.add_products
  {D : Std.Usize} {N : Std.Usize} (acc : Array (field.Wide D) N)
  (kappa : Array (field.Wide D) N) (v : Array (field.E D) N) :
  Result (Array (field.Wide D) N)
  := do
  table.eval.add_products_loop { start := 0#usize, «end» := N } acc kappa v

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::eval_n]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.Terms.eval_n_loop.body
  {D : Std.Usize} {N : Std.Usize} (tval : alloc.vec.Vec (Array (field.E D) N))
  (kappa : alloc.vec.Vec (Array (field.Wide D) N))
  (iter : core.ops.range.Range Std.Usize) (acc : Array (field.Wide D) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.Wide D)
    N)) (Array (field.Wide D) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some t =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (field.Wide D) N)) kappa t
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (field.E D) N)) tval t
    let acc1 ← table.eval.add_products acc a a1
    ok (cont (iter1, acc1))

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::eval_n]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.Terms.eval_n_loop
  {D : Std.Usize} {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (tval : alloc.vec.Vec (Array (field.E D) N))
  (kappa : alloc.vec.Vec (Array (field.Wide D) N))
  (acc : Array (field.Wide D) N) :
  Result (Array (field.Wide D) N)
  := do
  loop
    (fun (iter1, acc1) => table.eval.Terms.eval_n_loop.body tval kappa iter1
      acc1)
    (iter, acc)

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::eval_n]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.Terms.eval_n
  {D : Std.Usize} {N : Std.Usize} (self : table.terms.Terms D)
  (tb : Array (table.eval.Tables D) N) :
  Result (core.result.Result (Array (field.E D) N) base.Error)
  := do
  let r ← table.eval.Terms.template_values self tb
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← table.eval.Terms.kappas self tb
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let w ← field.Wide.zero D
      let acc := Array.repeat N w
      let i := alloc.vec.Vec.len val1
      let acc1 ←
        table.eval.Terms.eval_n_loop { start := 0#usize, «end» := i } val val1
          acc
      let a ← table.eval.reduced acc1
      ok (core.result.Result.Ok a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array (field.E D) N) (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array (field.E D) N) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::eval::type_table]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.type_table_loop.body
  {D : Std.Usize} (pt : Slice (field.E D))
  (iter : core.ops.range.Range Std.Usize) (o : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E D))) (alloc.vec.Vec (field.E D)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some t =>
    let e ← field.eq_at pt t
    let o2 ← alloc.vec.Vec.push o e
    ok (cont (iter1, o2))

/-- [aggregate_verify::table::eval::type_table]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.type_table_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (pt : Slice (field.E D)) (o : alloc.vec.Vec (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  loop
    (fun (iter1, o1) => table.eval.type_table_loop.body pt iter1 o1)
    (iter, o)

/-- [aggregate_verify::table::eval::type_table]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.type_table
  {D : Std.Usize} (pt : Slice (field.E D)) (n : Std.Usize) :
  Result (alloc.vec.Vec (field.E D))
  := do
  let o := alloc.vec.Vec.with_capacity (field.E D) n
  table.eval.type_table_loop { start := 0#usize, «end» := n } pt o

/-- [aggregate_verify::table::eval::push_scaled]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.push_scaled_loop.body
  {D : Std.Usize} (x : field.E D) (col : Slice (field.E D))
  (iter : core.ops.range.Range Std.Usize) (o : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E D))) (alloc.vec.Vec (field.E D)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some c =>
    let e ← Slice.index_usize col c
    let e1 ← field.E.Insts.CoreOpsArithMulEE.mul x e
    let o2 ← alloc.vec.Vec.push o e1
    ok (cont (iter1, o2))

/-- [aggregate_verify::table::eval::push_scaled]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.push_scaled_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (o : alloc.vec.Vec (field.E D)) (x : field.E D) (col : Slice (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  loop
    (fun (iter1, o1) => table.eval.push_scaled_loop.body x col iter1 o1)
    (iter, o)

/-- [aggregate_verify::table::eval::push_scaled]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.push_scaled
  {D : Std.Usize} (o : alloc.vec.Vec (field.E D)) (x : field.E D)
  (col : Slice (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  let i := Slice.len col
  table.eval.push_scaled_loop { start := 0#usize, «end» := i } o x col

/-- [aggregate_verify::table::eval::outer_table]: loop body 1:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.outer_table_loop0_loop0.body
  {D : Std.Usize} (sel : Slice (field.E D)) (lo : Slice (field.E D))
  (col : Slice (field.E D)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (o : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E D))) (alloc.vec.Vec (field.E D)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some r =>
    let e ← Slice.index_usize sel s
    let e1 ← Slice.index_usize lo r
    let e2 ← field.E.Insts.CoreOpsArithMulEE.mul e e1
    let o2 ← table.eval.push_scaled o e2 col
    ok (cont (iter1, o2))

/-- [aggregate_verify::table::eval::outer_table]: loop 1:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.outer_table_loop0_loop0
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sel : Slice (field.E D)) (lo : Slice (field.E D)) (col : Slice (field.E D))
  (o : alloc.vec.Vec (field.E D)) (s : Std.Usize) :
  Result (alloc.vec.Vec (field.E D))
  := do
  loop
    (fun (iter1, o1) => table.eval.outer_table_loop0_loop0.body sel lo col s
      iter1 o1)
    (iter, o)

/-- [aggregate_verify::table::eval::outer_table]: loop body 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.eval.outer_table_loop0.body
  {D : Std.Usize} (sel : Slice (field.E D)) (lo : Slice (field.E D))
  (col : Slice (field.E D)) (iter : core.ops.range.Range Std.Usize)
  (o : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E D))) (alloc.vec.Vec (field.E D)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some s =>
    let i := Slice.len lo
    let o2 ←
      table.eval.outer_table_loop0_loop0 { start := 0#usize, «end» := i } sel
        lo col o s
    ok (cont (iter1, o2))

/-- [aggregate_verify::table::eval::outer_table]: loop 0:
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.eval.outer_table_loop0
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sel : Slice (field.E D)) (lo : Slice (field.E D)) (col : Slice (field.E D))
  (o : alloc.vec.Vec (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  loop
    (fun (iter1, o1) => table.eval.outer_table_loop0.body sel lo col iter1 o1)
    (iter, o)

/-- [aggregate_verify::table::eval::outer_table]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.outer_table
  {D : Std.Usize} (sel : Slice (field.E D)) (lo : Slice (field.E D))
  (col : Slice (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  let i := Slice.len sel
  let i1 := Slice.len lo
  let i2 ← i * i1
  let i3 := Slice.len col
  let i4 ← i2 * i3
  let o := alloc.vec.Vec.with_capacity (field.E D) i4
  let i5 := Slice.len sel
  table.eval.outer_table_loop0 { start := 0#usize, «end» := i5 } sel lo col o

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::tables]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.Terms.tables
  {D : Std.Usize} (self : table.terms.Terms D) (p : Slice (field.E D)) :
  Result (core.result.Result (table.eval.Tables D) base.Error)
  := do
  let mu ← lift (UScalar.cast .Usize self.mu_max)
  let m ← lift (UScalar.cast .Usize self.m_max)
  let lty ← lift (UScalar.cast .Usize self.lty)
  if mu < 6#usize
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    if m < 6#usize
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      if mu > 29#usize
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        if m > 30#usize
        then ok (core.result.Result.Err base.Error.Encoding)
        else
          if lty > 16#usize
          then ok (core.result.Result.Err base.Error.Encoding)
          else
            let i := Slice.len p
            let i1 ← mu + m
            let i2 ← i1 + 2#usize
            let i3 ← i2 + lty
            if i != i3
            then ok (core.result.Result.Err base.Error.Encoding)
            else
              let (pc, rest) ← core.slice.Slice.split_at p mu
              let (pr, rest1) ← core.slice.Slice.split_at rest m
              let (ps, pt) ← core.slice.Slice.split_at rest1 2#usize
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice (field.E D)) pc
                  { «end» := 6#usize }
              let e ← field.E.ONE D
              let col_lo ← field.eq_table s e
              let e1 ← field.E.ONE D
              let sel ← field.eq_table ps e1
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice (field.E D)) pr
                  { «end» := 5#usize }
              let e2 ← field.E.ONE D
              let v ← field.eq_table s1 e2
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice (field.E D)) pr
                  { «end» := 6#usize }
              let e3 ← field.E.ONE D
              let v1 ← field.eq_table s2 e3
              let s3 := alloc.vec.Vec.deref sel
              let v2 ← Array.index_usize (Array.make 2#usize [ v, v1 ]) 0#usize
              let s4 := alloc.vec.Vec.deref v2
              let s5 := alloc.vec.Vec.deref col_lo
              let v3 ← table.eval.outer_table s3 s4 s5
              let s6 := alloc.vec.Vec.deref sel
              let v4 ← Array.index_usize (Array.make 2#usize [ v, v1 ]) 1#usize
              let s7 := alloc.vec.Vec.deref v4
              let s8 := alloc.vec.Vec.deref col_lo
              let v5 ← table.eval.outer_table s6 s7 s8
              let s9 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice (field.E D))
                  pc { start := 6#usize }
              let e4 ← field.E.ONE D
              let v6 ← field.eq_table s9 e4
              let s10 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice (field.E D))
                  pr { start := 5#usize }
              let e5 ← field.E.ONE D
              let v7 ← field.eq_table s10 e5
              let s11 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice (field.E D))
                  pr { start := 6#usize }
              let e6 ← field.E.ONE D
              let v8 ← field.eq_table s11 e6
              let i4 := alloc.vec.Vec.len self.types
              let v9 ← table.eval.type_table pt i4
              ok (core.result.Result.Ok
                {
                  col_hi := v6,
                  row_hi := (Array.make 2#usize [ v7, v8 ]),
                  outer := (Array.make 2#usize [ v3, v5 ]),
                  ty_eq := v9
                })

/-- [aggregate_verify::table::eval::{aggregate_verify::table::terms::Terms<D>}::eval]:
    Source: 'aggregate/verify/src/table/eval.rs' -/
def _root_.aggregate_verify.table.eval.Terms.eval
  {D : Std.Usize} (self : table.terms.Terms D) (p : Slice (field.E D)) :
  Result (core.result.Result (field.E D) base.Error)
  := do
  let r ← table.eval.Terms.tables self p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← table.eval.Terms.eval_n self (Array.make 1#usize [ val ])
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let e ← Array.index_usize val1 0#usize
      ok (core.result.Result.Ok e)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (field.E D) (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (field.E D) (core.convert.FromSame base.Error) residual

end aggregate_verify
