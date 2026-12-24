-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.CoreSrcOption
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.SystemsPinned
import Rust.AggregateVerify.Funs.TableEval
import Rust.AggregateVerify.Funs.TableTerms
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.TableAccumulator
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::accumulator::TYPE_BITS]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.accumulator.TYPE_BITS : Std.Usize := 3#usize

/-- [aggregate_verify::table::accumulator::FIRST]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.accumulator.FIRST : Result Std.U32 :=
  1#u32 <<< table.accumulator.TYPE_BITS

/-- [aggregate_verify::table::accumulator::ROWS]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.table.accumulator.ROWS : Std.Usize := 18#usize

/-- [aggregate_verify::table::accumulator::weighs]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.weighs
  (t : table.terms.Terms 4#usize) (cols : Std.Usize)
  (x : table.terms.Term 4#usize) :
  Result Bool
  := do
  let i ← lift (UScalar.cast .Usize x.ty)
  let i1 := alloc.vec.Vec.len t.types
  let rb ←
    if i < i1
    then
      do
      let i2 ← lift (UScalar.cast .Usize x.ty)
      let td ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          table.terms.TypeDims) t.types i2
      ok td.rb
    else ok 0#u32
  let i2 ← table.accumulator.FIRST
  if x.ty >= i2
  then
    let i3 ← lift (UScalar.cast .U32 table.accumulator.ROWS)
    let i4 ← i3 - rb
    let i5 ← x.run.r0 >>> i4
    if i5 = 0#u64
    then let i6 ← cols - 6#usize
         let i7 ← x.run.c0 >>> i6
         ok (i7 = 0#u64)
    else ok false
  else ok false

/-- [aggregate_verify::table::accumulator::kept]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.kept_loop.body
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize)) (cols : Std.Usize)
  (place : Slice (Option Std.U32)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (table.terms.Term 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (table.terms.Term 4#usize))) (core.result.Result (alloc.vec.Vec
    (table.terms.Term 4#usize)) base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i3 =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term 4#usize)) v2 i3
    let b ←
      table.accumulator.weighs
        {
          mu_max := i,
          m_max := i1,
          lty := i2,
          types := v,
          templates := v1,
          terms := v2
        } cols x
    if b
    then
      let i4 ← lift (UScalar.cast .Usize x.tpl)
      let i5 := Slice.len place
      let found ←
        if i4 < i5
        then
          do
          let i6 ← lift (UScalar.cast .Usize x.tpl)
          Slice.index_usize place i6
        else ok none
      match found with
      | none => ok (done (core.result.Result.Err base.Error.Encoding))
      | some tpl =>
        let i6 ← table.accumulator.FIRST
        let i7 ← x.ty - i6
        let out1 ← alloc.vec.Vec.push out { x with ty := i7, tpl }
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [aggregate_verify::table::accumulator::kept]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.kept_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (i1 : Std.U32)
  (i2 : Std.U32) (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize)) (cols : Std.Usize)
  (place : Slice (Option Std.U32))
  (out : alloc.vec.Vec (table.terms.Term 4#usize)) :
  Result (core.result.Result (alloc.vec.Vec (table.terms.Term 4#usize))
    base.Error)
  := do
  loop
    (fun (iter1, out1) => table.accumulator.kept_loop.body i i1 i2 v v1 v2 cols
      place iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::accumulator::kept]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.kept
  (t : table.terms.Terms 4#usize) (cols : Std.Usize)
  (place : Slice (Option Std.U32)) :
  Result (core.result.Result (alloc.vec.Vec (table.terms.Term 4#usize))
    base.Error)
  := do
  let i := alloc.vec.Vec.len t.terms
  table.accumulator.kept_loop { start := 0#usize, «end» := i } t.mu_max 
    t.m_max t.lty t.types t.templates t.terms cols place (alloc.vec.Vec.new
    (table.terms.Term 4#usize))

/-- [aggregate_verify::table::accumulator::placed]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.placed_loop.body
  (v : alloc.vec.Vec (table.terms.Template 4#usize))
  (iter : core.ops.range.Range Std.Usize) (place : Slice (Option Std.U32))
  (out : alloc.vec.Vec (table.terms.Template 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    Std.U32)) × (alloc.vec.Vec (table.terms.Template 4#usize))) ((alloc.vec.Vec
    (table.terms.Template 4#usize)) × (Slice (Option Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, place))
  | some j =>
    let o1 ← Slice.index_usize place j
    let b := core.option.Option.is_some o1
    if b
    then
      let i := alloc.vec.Vec.len out
      let i1 ← lift (UScalar.cast .U32 i)
      let s ← Slice.update place j (some i1)
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (table.terms.Template 4#usize)) v j
      let t1 ← table.terms.Template.Insts.CoreCloneClone.clone t
      let out1 ← alloc.vec.Vec.push out t1
      ok (cont (iter1, s, out1))
    else ok (cont (iter1, place, out))

/-- [aggregate_verify::table::accumulator::placed]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.placed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (table.terms.Template 4#usize))
  (place : Slice (Option Std.U32))
  (out : alloc.vec.Vec (table.terms.Template 4#usize)) :
  Result ((alloc.vec.Vec (table.terms.Template 4#usize)) × (Slice (Option
    Std.U32)))
  := do
  loop
    (fun (iter1, place1, out1) => table.accumulator.placed_loop.body v iter1
      place1 out1)
    (iter, place, out)

/-- [aggregate_verify::table::accumulator::placed]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.placed
  (t : table.terms.Terms 4#usize) (place : Slice (Option Std.U32)) :
  Result ((alloc.vec.Vec (table.terms.Template 4#usize)) × (Slice (Option
    Std.U32)))
  := do
  let i := alloc.vec.Vec.len t.templates
  table.accumulator.placed_loop { start := 0#usize, «end» := i } t.templates
    place (alloc.vec.Vec.new (table.terms.Template 4#usize))

/-- [aggregate_verify::table::accumulator::used]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.used_loop.body
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize)) (cols : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (place : alloc.vec.Vec (Option Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.U32))) (core.result.Result (alloc.vec.Vec (Option Std.U32))
    base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok place))
  | some i3 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term 4#usize)) v2 i3
    let b ←
      table.accumulator.weighs
        {
          mu_max := i,
          m_max := i1,
          lty := i2,
          types := v,
          templates := v1,
          terms := v2
        } cols t
    if b
    then
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (table.terms.Term 4#usize)) v2 i3
      let old ← lift (UScalar.cast .Usize t1.tpl)
      let i4 := alloc.vec.Vec.len place
      if old >= i4
      then ok (done (core.result.Result.Err base.Error.Encoding))
      else
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option Std.U32)) place old
        let place1 := index_mut_back (some 0#u32)
        ok (cont (iter1, place1))
    else ok (cont (iter1, place))

/-- [aggregate_verify::table::accumulator::used]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.used_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (i1 : Std.U32)
  (i2 : Std.U32) (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize)) (cols : Std.Usize)
  (place : alloc.vec.Vec (Option Std.U32)) :
  Result (core.result.Result (alloc.vec.Vec (Option Std.U32)) base.Error)
  := do
  loop
    (fun (iter1, place1) => table.accumulator.used_loop.body i i1 i2 v v1 v2
      cols iter1 place1)
    (iter, place)

/-- [aggregate_verify::table::accumulator::used]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.used
  (t : table.terms.Terms 4#usize) (cols : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Option Std.U32)) base.Error)
  := do
  let i := alloc.vec.Vec.len t.templates
  let place ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneU32) none i
  let i1 := alloc.vec.Vec.len t.terms
  table.accumulator.used_loop { start := 0#usize, «end» := i1 } t.mu_max
    t.m_max t.lty t.types t.templates t.terms cols place

/-- [aggregate_verify::table::accumulator::TABLES]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.accumulator.TABLES : Std.Usize := 6#usize

/-- [aggregate_verify::table::accumulator::cut_types]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.cut_types_loop.body
  (v : alloc.vec.Vec table.terms.TypeDims) (cols : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec table.terms.TypeDims) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    table.terms.TypeDims)) (core.result.Result (alloc.vec.Vec
    table.terms.TypeDims) base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        table.terms.TypeDims) v i
    let i1 ← table.accumulator.FIRST
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 + table.accumulator.TABLES
    if i < i3
    then
      if d.mu > cols
      then ok (done (core.result.Result.Err base.Error.Encoding))
      else
        let i4 ← lift (UScalar.cast .U32 table.accumulator.ROWS)
        if d.m > i4
        then ok (done (core.result.Result.Err base.Error.Encoding))
        else
          let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 d.mu cols
          let i6 ← lift (UScalar.cast .U32 table.accumulator.ROWS)
          let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 d.m i6
          let out1 ← alloc.vec.Vec.push out { d with mu := i5, m := i7 }
          ok (cont (iter1, out1))
    else
      let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 d.mu cols
      let i5 ← lift (UScalar.cast .U32 table.accumulator.ROWS)
      let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 d.m i5
      let out1 ← alloc.vec.Vec.push out { d with mu := i4, m := i6 }
      ok (cont (iter1, out1))

/-- [aggregate_verify::table::accumulator::cut_types]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.cut_types_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec table.terms.TypeDims) (cols : Std.U32)
  (out : alloc.vec.Vec table.terms.TypeDims) :
  Result (core.result.Result (alloc.vec.Vec table.terms.TypeDims) base.Error)
  := do
  loop
    (fun (iter1, out1) => table.accumulator.cut_types_loop.body v cols iter1
      out1)
    (iter, out)

/-- [aggregate_verify::table::accumulator::cut_types]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.cut_types
  (t : table.terms.Terms 4#usize) (cols : Std.U32) :
  Result (core.result.Result (alloc.vec.Vec table.terms.TypeDims) base.Error)
  := do
  let i ← table.accumulator.FIRST
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 := alloc.vec.Vec.len t.types
  table.accumulator.cut_types_loop { start := i1, «end» := i2 } t.types cols
    (alloc.vec.Vec.new table.terms.TypeDims)

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::at]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.Accumulator.at
  (t : table.terms.Terms 4#usize) (stack : layout.Stack) (cols : Std.Usize) :
  Result (core.result.Result table.accumulator.Accumulator base.Error)
  := do
  let r ← table.terms.Terms.check_form t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if stack.mu_max < cols
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      if stack.m_max < table.accumulator.ROWS
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        let i ← table.accumulator.TYPE_BITS + 1#usize
        if stack.lty != i
        then ok (core.result.Result.Err base.Error.Encoding)
        else
          let i1 ← lift (UScalar.cast .U32 cols)
          let r1 ← table.accumulator.cut_types t i1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r2 ← table.accumulator.used t cols
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val1)
              let (templates, s1) ← table.accumulator.placed t s
              let val2 := deref_mut_back s1
              let s2 := alloc.vec.Vec.deref val2
              let r3 ← table.accumulator.kept t cols s2
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let i2 ← lift (UScalar.cast .U32 cols)
                let i3 ← lift (UScalar.cast .U32 table.accumulator.ROWS)
                let i4 ← lift (UScalar.cast .U32 table.accumulator.TYPE_BITS)
                let r4 ←
                  table.terms.Terms.check_form
                    {
                      mu_max := i2,
                      m_max := i3,
                      lty := i4,
                      types := val,
                      templates,
                      terms := val3
                    }
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok
                    {
                      stack,
                      cols,
                      terms :=
                        {
                          mu_max := i2,
                          m_max := i3,
                          lty := i4,
                          types := val,
                          templates,
                          terms := val3
                        }
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    table.accumulator.Accumulator (core.convert.FromSame
                    base.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  table.accumulator.Accumulator (core.convert.FromSame
                  base.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                table.accumulator.Accumulator (core.convert.FromSame
                base.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              table.accumulator.Accumulator (core.convert.FromSame base.Error)
              residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      table.accumulator.Accumulator (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::accumulator::COLS]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.table.accumulator.COLS : Std.Usize := 19#usize

/-- [aggregate_verify::table::accumulator::columns]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.columns (ln : Std.U8) : Result Std.Usize := do
  if ln > 10#u8
  then let i ← lift (UScalar.cast .Usize ln)
       i + 9#usize
  else ok table.accumulator.COLS

/-- [aggregate_verify::table::accumulator::constant]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.constant
  (st : layout.Stack) (cols : Std.Usize) (k : Std.Usize) :
  Result (Option Std.U64)
  := do
  let top ← st.mu_max + st.m_max
  let i ← top + 2#usize
  let i1 ← i + table.accumulator.TYPE_BITS
  if k >= i1
  then ok (some 1#u64)
  else
    if cols <= k
    then
      if k < st.mu_max
      then ok (some 0#u64)
      else
        let i2 ← st.mu_max + table.accumulator.ROWS
        if i2 <= k
        then if k < top
             then ok (some 0#u64)
             else ok none
        else ok none
    else
      let i2 ← st.mu_max + table.accumulator.ROWS
      if i2 <= k
      then if k < top
           then ok (some 0#u64)
           else ok none
      else ok none

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::put]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.Accumulator.put_loop.body
  (self : table.accumulator.Accumulator) (drawn : Slice (field.E 4#usize))
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec (field.E 4#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E 4#usize))) (alloc.vec.Vec (field.E 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let o1 ← table.accumulator.constant self.stack self.cols k
    match o1 with
    | none =>
      let e ← Slice.index_usize drawn k
      let p1 ← alloc.vec.Vec.push p e
      ok (cont (iter1, p1))
    | some c =>
      let p1 ←
        alloc.vec.Vec.push p (Array.make 4#usize [ c, 0#u64, 0#u64, 0#u64 ] :
          Array Std.U64 4#usize)
      ok (cont (iter1, p1))

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::put]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.Accumulator.put_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : table.accumulator.Accumulator) (drawn : Slice (field.E 4#usize))
  (p : alloc.vec.Vec (field.E 4#usize)) :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  loop
    (fun (iter1, p1) => table.accumulator.Accumulator.put_loop.body self drawn
      iter1 p1)
    (iter, p)

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::put]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.Accumulator.put
  (self : table.accumulator.Accumulator) (drawn : Slice (field.E 4#usize)) :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  let i := Slice.len drawn
  table.accumulator.Accumulator.put_loop { start := 0#usize, «end» := i } self
    drawn (alloc.vec.Vec.new (field.E 4#usize))

/-- [aggregate_verify::table::accumulator::coordinates]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.coordinates (st : layout.Stack) : Result Std.Usize := do
  let i ← st.mu_max + st.m_max
  let i1 ← i + 2#usize
  i1 + st.lty

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::free]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.Accumulator.free_loop.body
  (s : layout.Stack) (i : Std.Usize) (p : Slice (field.E 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (field.E 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E 4#usize))) (alloc.vec.Vec (field.E 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let o1 ← table.accumulator.constant s i k
    let b := core.option.Option.is_none o1
    if b
    then
      let e ← Slice.index_usize p k
      let kept1 ← alloc.vec.Vec.push kept e
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::free]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.Accumulator.free_loop
  (iter : core.ops.range.Range Std.Usize) (s : layout.Stack) (i : Std.Usize)
  (p : Slice (field.E 4#usize)) (kept : alloc.vec.Vec (field.E 4#usize)) :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  loop
    (fun (iter1, kept1) => table.accumulator.Accumulator.free_loop.body s i p
      iter1 kept1)
    (iter, kept)

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::free]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.Accumulator.free
  (self : table.accumulator.Accumulator) (p : Slice (field.E 4#usize)) :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  let i := Slice.len p
  let i1 ← table.accumulator.coordinates self.stack
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  table.accumulator.Accumulator.free_loop { start := 0#usize, «end» := i2 }
    self.stack self.cols p (alloc.vec.Vec.new (field.E 4#usize))

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::planned]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.Accumulator.planned
  (self : table.accumulator.Accumulator) (s : Slice (field.E 4#usize)) :
  Result (Option (field.E 4#usize))
  := do
  ok none

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::value]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.Accumulator.value
  (self : table.accumulator.Accumulator) (p : Slice (field.E 4#usize)) :
  Result (core.result.Result (field.E 4#usize) base.Error)
  := do
  let i := Slice.len p
  let i1 ← table.accumulator.coordinates self.stack
  if i != i1
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let free ← table.accumulator.Accumulator.free self p
    let s := alloc.vec.Vec.deref free
    let o ← table.accumulator.Accumulator.planned self s
    match o with
    | none =>
      let s1 := alloc.vec.Vec.deref free
      table.eval.Terms.eval self.terms s1
    | some v => ok (core.result.Result.Ok v)

/-- [aggregate_verify::table::accumulator::TIE_TAG]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.accumulator.TIE_TAG : Slice Std.U8 :=
  Array.to_slice
    (Array.make 21#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 116#u8, 97#u8, 98#u8, 108#u8, 101#u8, 45#u8, 112#u8, 97#u8,
      114#u8, 116#u8, 115#u8
      ])

/-- [aggregate_verify::table::accumulator::{aggregate_verify::table::accumulator::Accumulator}::test]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.Accumulator.test
  (self : table.accumulator.Accumulator) (whole : table.terms.Terms 4#usize)
  (key : Slice Std.U64) :
  Result (Option Unit)
  := do
  let i ← table.accumulator.coordinates self.stack
  let v ← systems.pinned.table_point 4#usize key i table.accumulator.TIE_TAG
  let s := alloc.vec.Vec.deref v
  let p ← table.accumulator.Accumulator.put self s
  let s1 := alloc.vec.Vec.deref p
  let r ← table.eval.Terms.eval whole s1
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 := alloc.vec.Vec.deref p
    let v1 ← table.accumulator.Accumulator.free self s2
    let s3 := alloc.vec.Vec.deref v1
    let r1 ← table.eval.Terms.eval self.terms s3
    let o1 ← core.result.Result.ok r1
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ←
        core.cmp.PartialEq.ne.trait_default (field.E.Insts.CoreCmpPartialEqE
          4#usize) val1 val
      if b
      then ok none
      else
        let s4 := alloc.vec.Vec.deref p
        let r2 ← table.accumulator.Accumulator.value self s4
        let o2 ← core.result.Result.ok r2
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let b1 ← field.E.Insts.CoreCmpPartialEqE.eq val2 val
          core.bool.Bool.then_some b1 ()
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            Unit residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Unit residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Unit residual

/-- [aggregate_verify::table::accumulator::words]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.words (cols : Std.Usize) : Result Std.Usize := do
  let i ← cols + table.accumulator.ROWS
  let i1 ← i + 2#usize
  let i2 ← i1 + table.accumulator.TYPE_BITS
  let i3 ← i2 + 1#usize
  systems.ED * i3

/-- [aggregate_verify::table::accumulator::ACC_WORDS]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.accumulator.ACC_WORDS : Result Std.Usize :=
  table.accumulator.words table.accumulator.COLS

/-- [aggregate_verify::table::accumulator::carry]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.carry
  (out : alloc.vec.Vec Std.U64) (carried : Slice Std.U64) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i1 := Slice.len carried
  let i2 ← i1 / systems.ED
  if i < i2
  then
    let i3 ← systems.ED * i
    let i4 ← i + 1#usize
    let i5 ← systems.ED * i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) carried { start := i3, «end» := i5 }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
  else
    let a := Array.repeat 4#usize 0#u64
    let s ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s

/-- [aggregate_verify::table::accumulator::expand_at]: loop body 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.accumulator.expand_at_loop.body
  (st : layout.Stack) (cols : Std.Usize) (carried : Slice Std.U64)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, next))
  | some i =>
    let i1 ← n - 1#usize
    let i2 ← i1 - i
    let o1 ← table.accumulator.constant st cols i2
    match o1 with
    | none =>
      let out1 ← table.accumulator.carry out carried next
      let next1 ← next + 1#usize
      ok (cont (iter1, out1, next1))
    | some x =>
      let s ←
        lift (Array.to_slice (Array.make 4#usize [ x, 0#u64, 0#u64, 0#u64 ]))
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
      ok (cont (iter1, out1, next))

/-- [aggregate_verify::table::accumulator::expand_at]: loop 0:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.accumulator.expand_at_loop
  (iter : core.ops.range.Range Std.Usize) (st : layout.Stack)
  (cols : Std.Usize) (carried : Slice Std.U64) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, next1) => table.accumulator.expand_at_loop.body st cols
      carried n iter1 out1 next1)
    (iter, out, next)

/-- [aggregate_verify::table::accumulator::expand_at]:
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
def _root_.aggregate_verify.table.accumulator.expand_at
  (st : layout.Stack) (cols : Std.Usize) (carried : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let n ← table.accumulator.coordinates st
  let (out, next) ←
    table.accumulator.expand_at_loop { start := 0#usize, «end» := n } st cols
      carried n (alloc.vec.Vec.new Std.U64) 0#usize
  table.accumulator.carry out carried next

end aggregate_verify
