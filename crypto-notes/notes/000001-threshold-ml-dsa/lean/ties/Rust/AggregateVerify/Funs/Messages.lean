-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.ApiMessage
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.InnerHash
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.MessageForms
import Rust.AggregateVerify.Funs.Padding
import Rust.AggregateVerify.Funs.Picked
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.FormsTwoLayer
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.Messages
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::messages::TIE_STACK]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.TIE_STACK : layout.Stack :=
  { mu_max := 22#usize, m_max := 21#usize, lty := 4#usize }

/-- [aggregate_verify::messages::LEAF]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.LEAF : Std.Usize := 2#usize

/-- [aggregate_verify::messages::weights]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.weights_loop.body
  (of : Slice Std.Usize) (leaf : Slice (field.E 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (field.E 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E
    4#usize) 4#usize)) (Option (Array (field.E 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some sums))
  | some c =>
    let i ← Slice.index_usize of c
    let i1 ← 1#usize <<< messages.LEAF
    if i >= i1
    then ok (done none)
    else
      let i2 ← Slice.index_usize of c
      let (e, index_mut_back) ← Array.index_mut_usize sums i2
      let e1 ← Slice.index_usize leaf c
      let e2 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign e e1
      let a := index_mut_back e2
      ok (cont (iter1, a))

/-- [aggregate_verify::messages::weights]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.weights_loop
  (iter : core.ops.range.Range Std.Usize) (of : Slice Std.Usize)
  (leaf : Slice (field.E 4#usize)) (sums : Array (field.E 4#usize) 4#usize) :
  Result (Option (Array (field.E 4#usize) 4#usize))
  := do
  loop
    (fun (iter1, sums1) => messages.weights_loop.body of leaf iter1 sums1)
    (iter, sums)

/-- [aggregate_verify::messages::weights]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.weights
  (of : Slice Std.Usize) (leaf : Slice (field.E 4#usize)) :
  Result (Option (Array (field.E 4#usize) 4#usize))
  := do
  let e ← field.E.ZERO 4#usize
  let sums := Array.repeat 4#usize e
  let i := Slice.len of
  let i1 := Slice.len leaf
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  messages.weights_loop { start := 0#usize, «end» := i2 } of leaf sums

/-- [aggregate_verify::messages::zeros]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.zeros_loop.body
  (r : Slice (field.E 4#usize)) (iter : core.ops.range.Range Std.Usize)
  (x : field.E 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E 4#usize))
    (field.E 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let e ← Slice.index_usize r i
    let e1 ← field.E.ONE 4#usize
    let e2 ← field.E.Insts.CoreOpsArithAddEE.add e1 e
    let x1 ← field.E.Insts.CoreOpsArithMulEE.mul x e2
    ok (cont (iter1, x1))

/-- [aggregate_verify::messages::zeros]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.zeros_loop
  (iter : core.ops.range.Range Std.Usize) (x : field.E 4#usize)
  (r : Slice (field.E 4#usize)) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (iter1, x1) => messages.zeros_loop.body r iter1 x1)
    (iter, x)

/-- [aggregate_verify::messages::zeros]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.zeros
  (x : field.E 4#usize) (r : Slice (field.E 4#usize)) :
  Result (field.E 4#usize)
  := do
  let i := Slice.len r
  messages.zeros_loop { start := 0#usize, «end» := i } x r

/-- [aggregate_verify::messages::CODE]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.CODE : Std.Usize := 14#usize

/-- [aggregate_verify::messages::ROW]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.ROW : Std.Usize := 20#usize

/-- [aggregate_verify::messages::table_by]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.table_by
  (st : layout.Stack) (ln : Std.Usize) (of : Slice Std.Usize)
  (p : Slice (field.E 4#usize)) :
  Result (Option ((Array (field.E 4#usize) 4#usize) × (Slice (field.E 4#usize))
    × (alloc.vec.Vec (field.E 4#usize))))
  := do
  let o ← core.slice.Slice.split_at_checked p st.mu_max
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p1 =>
    let (cols, rest) := p1
    let o1 ← core.slice.Slice.split_at_checked rest st.m_max
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue p2 =>
      let (rows, rest1) := p2
      let o2 ← core.slice.Slice.split_at_checked rest1 2#usize
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue p3 =>
        let (selector, code) := p3
        let i := Slice.len code
        if i != 4#usize
        then ok none
        else
          let o3 ← core.slice.Slice.split_at_checked cols messages.LEAF
          let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue p4 =>
            let (leaf, cols1) := p4
            let o4 ← core.slice.Slice.split_at_checked cols1 ln
            let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue p5 =>
              let (slot, above) := p5
              let i1 ← messages.ROW - 2#usize
              let o5 ← core.slice.Slice.split_at_checked rows i1
              let cf5 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue p6 =>
                let (rows1, higher) := p6
                let e ← field.eq_at code messages.CODE
                let e1 ← messages.zeros e above
                let scale ← messages.zeros e1 higher
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice (field.E
                    4#usize)) rows1 { «end» := 4#usize }
                let row ←
                  alloc.slice.Slice.to_vec (field.E.Insts.CoreCloneClone
                    4#usize) s
                let row1 ←
                  alloc.vec.Vec.extend_from_slice (field.E.Insts.CoreCloneClone
                    4#usize) row selector
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice (field.E
                    4#usize)) rows1 { start := 4#usize }
                let row2 ←
                  alloc.vec.Vec.extend_from_slice (field.E.Insts.CoreCloneClone
                    4#usize) row1 s1
                let v ← field.eq_table leaf scale
                let s2 := alloc.vec.Vec.deref v
                let o6 ← messages.weights of s2
                let cf6 ←
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch o6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  ok (some (val, slot, row2))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    ((Array (field.E 4#usize) 4#usize) × (Slice (field.E
                    4#usize)) × (alloc.vec.Vec (field.E 4#usize))) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  ((Array (field.E 4#usize) 4#usize) × (Slice (field.E
                  4#usize)) × (alloc.vec.Vec (field.E 4#usize))) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                ((Array (field.E 4#usize) 4#usize) × (Slice (field.E 4#usize))
                × (alloc.vec.Vec (field.E 4#usize))) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              ((Array (field.E 4#usize) 4#usize) × (Slice (field.E 4#usize)) ×
              (alloc.vec.Vec (field.E 4#usize))) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((Array (field.E 4#usize) 4#usize) × (Slice (field.E 4#usize)) ×
          (alloc.vec.Vec (field.E 4#usize))) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((Array (field.E 4#usize) 4#usize) × (Slice (field.E 4#usize)) ×
        (alloc.vec.Vec (field.E 4#usize))) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array (field.E 4#usize) 4#usize) × (Slice (field.E 4#usize)) ×
      (alloc.vec.Vec (field.E 4#usize))) residual

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::word]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.Row.word_loop.body
  (self : messages.Row) (w : Std.U64) (s : field.E 4#usize) :
  Result (ControlFlow (Std.U64 × (field.E 4#usize)) (field.E 4#usize))
  := do
  if w != 0#u64
  then
    let i ← core.num.U64.trailing_zeros w
    let i1 ← lift (UScalar.cast .Usize i)
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
        4#usize)) self.bits i1
    let s1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign s e
    let i2 ← w - 1#u64
    let w1 ← lift (w &&& i2)
    ok (cont (w1, s1))
  else ok (done s)

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::word]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.Row.word_loop
  (self : messages.Row) (w : Std.U64) (s : field.E 4#usize) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (w1, s1) => messages.Row.word_loop.body self w1 s1)
    (w, s)

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::word]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.Row.word
  (self : messages.Row) (w : Std.U64) : Result (field.E 4#usize) := do
  let s ← field.E.ZERO 4#usize
  messages.Row.word_loop self w s

/-- [aggregate_verify::messages::WORDS]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.WORDS : Std.Usize := 27#usize

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::at]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.Row.at_loop.body
  (self : messages.Row) (words : Array Std.U64 27#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : field.Wide 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Wide 4#usize))
    (field.Wide 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize words i
    if i1 != 0#u64
    then
      let e ← Array.index_usize self.words i
      let i2 ← Array.index_usize words i
      let e1 ← messages.Row.word self i2
      let sum1 ← field.Wide.add_mul sum e e1
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::at]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.Row.at_loop
  (iter : core.ops.range.Range Std.Usize) (self : messages.Row)
  (words : Array Std.U64 27#usize) (sum : field.Wide 4#usize) :
  Result (field.Wide 4#usize)
  := do
  loop
    (fun (iter1, sum1) => messages.Row.at_loop.body self words iter1 sum1)
    (iter, sum)

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::at]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.Row.at
  (self : messages.Row) (words : Array Std.U64 27#usize) :
  Result (field.E 4#usize)
  := do
  let sum ← field.Wide.zero 4#usize
  let sum1 ←
    messages.Row.at_loop { start := 0#usize, «end» := messages.WORDS } self
      words sum
  field.Wide.reduce sum1

/-- [aggregate_verify::messages::leaf_placed]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.leaf_placed_loop.body
  (spare : Std.Usize) (pool : Slice api.message.Message)
  («at» : Slice Std.Usize) (row : messages.Row)
  (e : alloc.vec.Vec (field.E 4#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : field.E 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E 4#usize))
    (field.E 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← lift (core.num.Usize.saturating_sub j spare)
    let place ← Slice.index_usize «at» i
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
        4#usize)) e j
    let m ← Slice.index_usize pool place
    let a ← api.message.Message.impl.words m
    let e2 ← messages.Row.at row a
    let e3 ← field.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let sum1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign sum e3
    ok (cont (iter1, sum1))

/-- [aggregate_verify::messages::leaf_placed]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.leaf_placed_loop
  (iter : core.ops.range.Range Std.Usize) (spare : Std.Usize)
  (pool : Slice api.message.Message) («at» : Slice Std.Usize)
  (row : messages.Row) (e : alloc.vec.Vec (field.E 4#usize))
  (sum : field.E 4#usize) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (iter1, sum1) => messages.leaf_placed_loop.body spare pool «at» row e
      iter1 sum1)
    (iter, sum)

/-- [aggregate_verify::messages::leaf_placed]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.leaf_placed
  (spare : Std.Usize) (weight : field.E 4#usize)
  (pool : Slice api.message.Message) («at» : Slice Std.Usize)
  (slot : Slice (field.E 4#usize)) (row : messages.Row) :
  Result (field.E 4#usize)
  := do
  let e ← field.eq_table slot weight
  let b ← core.slice.Slice.is_empty «at»
  let slots ←
    if b
    then ok 0#usize
    else
      do
      let i := alloc.vec.Vec.len e
      let i1 := Slice.len «at»
      let i2 ← spare + i1
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
  let sum ← field.E.ZERO 4#usize
  messages.leaf_placed_loop { start := 0#usize, «end» := slots } spare pool
    «at» row e sum

/-- [aggregate_verify::messages::LONG]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.LONG : Std.Usize := 26#usize

/-- [aggregate_verify::messages::SHORT]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.SHORT : Std.Usize := 9#usize

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::new]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.Row.new_loop0.body
  (row : Slice (field.E 4#usize)) (iter : core.ops.range.Range Std.Usize)
  (r : Array (field.E 4#usize) 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E
    4#usize) 20#usize)) (Array (field.E 4#usize) 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let e ← Slice.index_usize row i
    let a ← Array.update r i e
    ok (cont (iter1, a))

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::new]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.Row.new_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice (field.E 4#usize))
  (r : Array (field.E 4#usize) 20#usize) :
  Result (Array (field.E 4#usize) 20#usize)
  := do
  loop
    (fun (iter1, r1) => messages.Row.new_loop0.body row iter1 r1)
    (iter, r)

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::new]: loop body 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.Row.new_loop1.body
  (c : field.E 4#usize) (idx : alloc.vec.Vec (field.E 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (words : Array (field.E 4#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E
    4#usize) 27#usize)) (Array (field.E 4#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ←
      if i < messages.SHORT
      then 8#usize + i
      else do
           let i2 ← 32#usize + i
           i2 - messages.SHORT
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
        4#usize)) idx i1
    let e1 ← field.E.Insts.CoreOpsArithMulEE.mul c e
    let a ← Array.update words i e1
    ok (cont (iter1, a))

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::new]: loop 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.Row.new_loop1
  (iter : core.ops.range.Range Std.Usize) (c : field.E 4#usize)
  (idx : alloc.vec.Vec (field.E 4#usize))
  (words : Array (field.E 4#usize) 27#usize) :
  Result (Array (field.E 4#usize) 27#usize)
  := do
  loop
    (fun (iter1, words1) => messages.Row.new_loop1.body c idx iter1 words1)
    (iter, words)

/-- [aggregate_verify::messages::{aggregate_verify::messages::Row}::new]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.Row.new
  (row : Slice (field.E 4#usize)) : Result messages.Row := do
  let e ← field.E.ZERO 4#usize
  let r := Array.repeat 20#usize e
  let i := Slice.len row
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i messages.ROW
  let r1 ← messages.Row.new_loop0 { start := 0#usize, «end» := i1 } row r
  let c ← Array.index_usize r1 6#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice (field.E 4#usize))) r1
      { start := 7#usize, «end» := 13#usize }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice (field.E 4#usize))) r1
      { start := 13#usize }
  let e1 ← field.eq_at s1 0#usize
  let idx ← field.eq_table s e1
  let e2 ← field.E.ONE 4#usize
  let e3 ← field.E.Insts.CoreOpsArithAddEE.add e2 c
  let e4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
      4#usize)) idx 2#usize
  let e5 ← field.E.Insts.CoreOpsArithMulEE.mul e3 e4
  let words := Array.repeat 27#usize e5
  let words1 ←
    messages.Row.new_loop1 { start := 0#usize, «end» := messages.LONG } c idx
      words
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (field.E 4#usize))) r1
      { «end» := 6#usize }
  let e6 ← field.E.ONE 4#usize
  let v ← field.eq_table s2 e6
  ok { bits := v, words := words1 }

/-- [aggregate_verify::messages::value_placed]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.value_placed_loop.body
  (spare : Std.Usize) (weights : Slice (field.E 4#usize))
  (pool : Slice api.message.Message) (lists : Slice (alloc.vec.Vec Std.Usize))
  (slot : Slice (field.E 4#usize)) (row : messages.Row)
  (iter : core.ops.range.Range Std.Usize) (sum : field.E 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E 4#usize))
    (field.E 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let e ← Slice.index_usize weights c
    let v ← Slice.index_usize lists c
    let s := alloc.vec.Vec.deref v
    let e1 ← messages.leaf_placed spare e pool s slot row
    let sum1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_verify::messages::value_placed]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.value_placed_loop
  (iter : core.ops.range.Range Std.Usize) (spare : Std.Usize)
  (weights : Slice (field.E 4#usize)) (pool : Slice api.message.Message)
  (lists : Slice (alloc.vec.Vec Std.Usize)) (slot : Slice (field.E 4#usize))
  (row : messages.Row) (sum : field.E 4#usize) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (iter1, sum1) => messages.value_placed_loop.body spare weights pool
      lists slot row iter1 sum1)
    (iter, sum)

/-- [aggregate_verify::messages::value_placed]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.value_placed
  (spare : Std.Usize) (weights : Slice (field.E 4#usize))
  (pool : Slice api.message.Message) (lists : Slice (alloc.vec.Vec Std.Usize))
  (slot : Slice (field.E 4#usize)) (row : Slice (field.E 4#usize)) :
  Result (field.E 4#usize)
  := do
  let row1 ← messages.Row.new row
  let sum ← field.E.ZERO 4#usize
  let i := Slice.len weights
  let i1 := Slice.len lists
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  messages.value_placed_loop { start := 0#usize, «end» := i2 } spare weights
    pool lists slot row1 sum

/-- [aggregate_verify::messages::table_plain]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.table_plain
  (spare : Std.Usize) (pool : Slice api.message.Message)
  (lists : Array (alloc.vec.Vec Std.Usize) 4#usize) (ln : Std.Usize)
  (p : Slice (field.E 4#usize)) :
  Result (Option (field.E 4#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 0#usize, 1#usize, 2#usize, 3#usize ]))
  let o ← messages.table_by messages.TIE_STACK ln s p
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue t =>
    let (w, slot, row) := t
    let s1 ← lift (Array.to_slice w)
    let s2 ← lift (Array.to_slice lists)
    let s3 := alloc.vec.Vec.deref row
    let e ← messages.value_placed spare s1 pool s2 slot s3
    ok (some e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (field.E 4#usize) residual

/-- [aggregate_verify::messages::named]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.named_loop.body
  (of : Slice Std.Usize) (lists : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some c =>
    let i ← Slice.index_usize of c
    if i >= lists
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::messages::named]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.named_loop
  (iter : core.ops.range.Range Std.Usize) (of : Slice Std.Usize)
  (lists : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => messages.named_loop.body of lists iter1)
    iter

/-- [aggregate_verify::messages::named]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.named
  (of : Slice Std.Usize) (lists : Std.Usize) : Result Bool := do
  let i := Slice.len of
  messages.named_loop { start := 0#usize, «end» := i } of lists

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::run]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.run
  (self : messages.MessageList) (start : Std.Usize) :
  Result (Std.Usize × (Slice Std.U64))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.code start
  let i1 ← i >>> 16#i32
  let len ← lift (UScalar.cast .Usize i1)
  let i2 ← start + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) self.code { start := i2 }
  let i3 ← core.num.Usize.div_ceil len 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) s { «end» := i3 }
  ok (len, s1)

/-- [aggregate_verify::messages::body]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.body
  (list : messages.MessageList) (start : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← start + 1#usize
  let (_, s) ← messages.MessageList.run list start
  let i1 := Slice.len s
  ok (i, i1)

/-- [aggregate_verify::messages::bodies]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.bodies_loop.body
  (list : messages.MessageList) (block : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some r =>
    let i ← Slice.index_usize block r
    let p ← messages.body list i
    let all1 ← alloc.vec.Vec.push all p
    ok (cont (iter1, all1))

/-- [aggregate_verify::messages::bodies]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.bodies_loop
  (iter : core.ops.range.Range Std.Usize) (list : messages.MessageList)
  (block : Slice Std.Usize) (all : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, all1) => messages.bodies_loop.body list block iter1 all1)
    (iter, all)

/-- [aggregate_verify::messages::bodies]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.bodies
  (list : messages.MessageList) (block : Slice Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len block
  let all := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i
  let i1 := Slice.len block
  messages.bodies_loop { start := 0#usize, «end» := i1 } list block all

/-- [aggregate_verify::messages::weighed]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.weighed_loop.body
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) (w : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : field.E 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E 4#usize))
    (field.E 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← 4#usize * p
    let i1 ← w >>> i
    let i2 ← lift (i1 &&& 15#u64)
    let i3 ← lift (UScalar.cast .Usize i2)
    let a ← Array.index_usize t p
    let e ← Array.index_usize a i3
    let sum1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign sum e
    ok (cont (iter1, sum1))

/-- [aggregate_verify::messages::weighed]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) (w : Std.U64)
  (sum : field.E 4#usize) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (iter1, sum1) => messages.weighed_loop.body t w iter1 sum1)
    (iter, sum)

/-- [aggregate_verify::messages::weighed]:
    Source: 'aggregate/verify/src/messages.rs' -/
@[reducible]
def _root_.aggregate_verify.messages.weighed
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) (w : Std.U64)
  (sum : field.E 4#usize) :
  Result (field.E 4#usize)
  := do
  messages.weighed_loop { start := 0#usize, «end» := 16#usize } t w sum

/-- [aggregate_verify::messages::word]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.word
  (code : Slice Std.U64) (body : (Std.Usize × Std.Usize)) (i : Std.Usize) :
  Result Std.U64
  := do
  let (i1, i2) := body
  if i < i2
  then let i3 ← i1 + i
       Slice.index_usize code i3
  else ok 0#u64

/-- [aggregate_verify::messages::LOW]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.LOW : Std.Usize := 6#usize

/-- [aggregate_verify::messages::add_word]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.add_word_loop.body
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize)
  (code : Slice Std.U64) (bodies : Slice (Std.Usize × Std.Usize))
  (i : Std.Usize) (first : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (columns : Array (field.E 4#usize) 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E
    4#usize) 64#usize)) (Array (field.E 4#usize) 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some r =>
    let p ← Slice.index_usize bodies r
    let i1 ← messages.word code p i
    let i2 ← lift (i1 ^^^ first)
    let e ← Array.index_usize columns r
    let e1 ← messages.weighed t i2 e
    let a ← Array.update columns r e1
    ok (cont (iter1, a))

/-- [aggregate_verify::messages::add_word]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.add_word_loop
  (iter : core.ops.range.Range Std.Usize)
  (columns : Array (field.E 4#usize) 64#usize)
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize)
  (code : Slice Std.U64) (bodies : Slice (Std.Usize × Std.Usize))
  (i : Std.Usize) (first : Std.U64) :
  Result (Array (field.E 4#usize) 64#usize)
  := do
  loop
    (fun (iter1, columns1) => messages.add_word_loop.body t code bodies i first
      iter1 columns1)
    (iter, columns)

/-- [aggregate_verify::messages::add_word]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.add_word
  (columns : Array (field.E 4#usize) 64#usize)
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize)
  (code : Slice Std.U64) (bodies : Slice (Std.Usize × Std.Usize))
  (i : Std.Usize) (first : Std.U64) :
  Result (Array (field.E 4#usize) 64#usize)
  := do
  let i1 := Slice.len bodies
  let i2 ← 1#usize <<< messages.LOW
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
  messages.add_word_loop { start := 0#usize, «end» := i3 } columns t code
    bodies i first

/-- [aggregate_verify::messages::common]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.common_loop.body
  (code : Slice Std.U64) (bodies : Slice (Std.Usize × Std.Usize))
  (i : Std.Usize) (first : Std.U64) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some r =>
    let p ← Slice.index_usize bodies r
    let i1 ← messages.word code p i
    if i1 != first
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::messages::common]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.common_loop
  (iter : core.ops.range.Range Std.Usize) (code : Slice Std.U64)
  (bodies : Slice (Std.Usize × Std.Usize)) (i : Std.Usize) (first : Std.U64) :
  Result Bool
  := do
  loop
    (fun iter1 => messages.common_loop.body code bodies i first iter1)
    iter

/-- [aggregate_verify::messages::common]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.common
  (code : Slice Std.U64) (bodies : Slice (Std.Usize × Std.Usize))
  (i : Std.Usize) (first : Std.U64) :
  Result Bool
  := do
  let i1 := Slice.len bodies
  messages.common_loop { start := 0#usize, «end» := i1 } code bodies i first

/-- [aggregate_verify::messages::nibble]: loop body 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.nibble_loop0_loop0.body
  (b : Std.Usize) (x : field.E 4#usize) (iter : core.ops.range.Range Std.Usize)
  (t : Array (field.E 4#usize) 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E
    4#usize) 16#usize)) (Array (field.E 4#usize) 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some v =>
    let e ← Array.index_usize t v
    let e1 ← field.E.Insts.CoreOpsArithAddEE.add e x
    let i ← 1#usize <<< b
    let i1 ← i + v
    let a ← Array.update t i1 e1
    ok (cont (iter1, a))

/-- [aggregate_verify::messages::nibble]: loop 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.nibble_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (field.E 4#usize) 16#usize) (b : Std.Usize) (x : field.E 4#usize)
  :
  Result (Array (field.E 4#usize) 16#usize)
  := do
  loop
    (fun (iter1, t1) => messages.nibble_loop0_loop0.body b x iter1 t1)
    (iter, t)

/-- [aggregate_verify::messages::nibble]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.nibble_loop0.body
  (row : messages.Row) (i : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (field.E 4#usize) 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (field.E
    4#usize) 16#usize)) (Array (field.E 4#usize) 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some b =>
    let e ← Array.index_usize row.words i
    let i1 ← 4#usize * p
    let i2 ← i1 + b
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
        4#usize)) row.bits i2
    let x ← field.E.Insts.CoreOpsArithMulEE.mul e e1
    let i3 ← 1#usize <<< b
    let t1 ←
      messages.nibble_loop0_loop0 { start := 0#usize, «end» := i3 } t b x
    ok (cont (iter1, t1))

/-- [aggregate_verify::messages::nibble]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.nibble_loop0
  (iter : core.ops.range.Range Std.Usize) (row : messages.Row) (i : Std.Usize)
  (p : Std.Usize) (t : Array (field.E 4#usize) 16#usize) :
  Result (Array (field.E 4#usize) 16#usize)
  := do
  loop
    (fun (iter1, t1) => messages.nibble_loop0.body row i p iter1 t1)
    (iter, t)

/-- [aggregate_verify::messages::nibble]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.nibble
  (row : messages.Row) (i : Std.Usize) (p : Std.Usize) :
  Result (Array (field.E 4#usize) 16#usize)
  := do
  let e ← field.E.ZERO 4#usize
  let t := Array.repeat 16#usize e
  messages.nibble_loop0 { start := 0#usize, «end» := 4#usize } row i p t

/-- [aggregate_verify::messages::table]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.table_loop.body
  (row : messages.Row) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (field.E 4#usize) 16#usize) 16#usize)) (Array (Array (field.E 4#usize)
    16#usize) 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some p =>
    let a ← messages.nibble row i p
    let a1 ← Array.update t p a
    ok (cont (iter1, a1))

/-- [aggregate_verify::messages::table]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.table_loop
  (iter : core.ops.range.Range Std.Usize) (row : messages.Row) (i : Std.Usize)
  (t : Array (Array (field.E 4#usize) 16#usize) 16#usize) :
  Result (Array (Array (field.E 4#usize) 16#usize) 16#usize)
  := do
  loop
    (fun (iter1, t1) => messages.table_loop.body row i iter1 t1)
    (iter, t)

/-- [aggregate_verify::messages::table]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.table
  (row : messages.Row) (i : Std.Usize) :
  Result (Array (Array (field.E 4#usize) 16#usize) 16#usize)
  := do
  let e ← field.E.ZERO 4#usize
  let a := Array.repeat 16#usize e
  let t := Array.repeat 16#usize a
  messages.table_loop { start := 0#usize, «end» := 16#usize } row i t

/-- [aggregate_verify::messages::columns]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.columns_loop.body
  (row : messages.Row) (i : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (b : Bool)
  (bodies : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (columns : Array (field.E 4#usize) 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))) × (Array
    (field.E 4#usize) 64#usize)) ((Array (field.E 4#usize) 64#usize) ×
    (alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
    16#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (columns, tables))
  | some i2 =>
    let s := alloc.vec.Vec.deref v
    let p ←
      messages.body
        { count := i, code := v, starts := v1, most := i1, mixed := b } 0#usize
    let first ← messages.word s p i2
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref bodies
    let b1 ← messages.common s1 s2 i2 first
    if b1
    then ok (cont (iter1, tables, columns))
    else
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (Array (Array (field.E 4#usize) 16#usize) 16#usize))) tables i2
      let b2 := core.option.Option.is_none o1
      let tables1 ←
        if b2
        then
          do
          let a ← messages.table row i2
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize)))
              tables i2
          ok (index_mut_back (some a))
        else ok tables
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (Array (Array (field.E 4#usize) 16#usize) 16#usize))) tables1 i2
      match o2 with
      | none => ok (cont (iter1, tables1, columns))
      | some t =>
        let s3 := alloc.vec.Vec.deref v
        let s4 := alloc.vec.Vec.deref bodies
        let columns1 ← messages.add_word columns t s3 s4 i2 first
        ok (cont (iter1, tables1, columns1))

/-- [aggregate_verify::messages::columns]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.columns_loop
  (iter : core.ops.range.Range Std.Usize) (row : messages.Row)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (i : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (i1 : Std.Usize) (b : Bool)
  (bodies : alloc.vec.Vec (Std.Usize × Std.Usize))
  (columns : Array (field.E 4#usize) 64#usize) :
  Result ((Array (field.E 4#usize) 64#usize) × (alloc.vec.Vec (Option (Array
    (Array (field.E 4#usize) 16#usize) 16#usize))))
  := do
  loop
    (fun (iter1, tables1, columns1) => messages.columns_loop.body row i v v1 i1
      b bodies iter1 tables1 columns1)
    (iter, tables, columns)

/-- [aggregate_verify::messages::columns]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.columns
  (row : messages.Row)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (list : messages.MessageList) (block : Slice Std.Usize) :
  Result ((Array (field.E 4#usize) 64#usize) × (alloc.vec.Vec (Option (Array
    (Array (field.E 4#usize) 16#usize) 16#usize))))
  := do
  let bodies ← messages.bodies list block
  let e ← field.E.ZERO 4#usize
  let columns := Array.repeat 64#usize e
  let i := alloc.vec.Vec.len tables
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize list.most i
  messages.columns_loop { start := 0#usize, «end» := i1 } row tables 
    list.count list.code list.starts list.most list.mixed bodies columns

/-- [aggregate_verify::messages::block_of]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.block_of
  (spare : Std.Usize) (list : messages.MessageList) (b : Std.Usize) :
  Result ((Slice Std.Usize) × Std.Usize)
  := do
  let i ← b <<< messages.LOW
  let «from» ← lift (core.num.Usize.saturating_sub spare i)
  let i1 ← b <<< messages.LOW
  let i2 ← i1 + «from»
  let first ← i2 - spare
  let i3 ← 1#usize <<< messages.LOW
  let i4 ← first + i3
  let i5 ← i4 - «from»
  let i6 := alloc.vec.Vec.len list.starts
  let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i5 i6
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.Usize)
      list.starts { start := first, «end» := i7 }
  ok (s, «from»)

/-- [aggregate_verify::messages::blocks]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.blocks
  (spare : Std.Usize) (list : messages.MessageList)
  (high : Slice (field.E 4#usize)) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len list.starts
  let i1 ← spare + i
  let i2 ← 1#usize <<< messages.LOW
  let i3 ← core.num.Usize.div_ceil i1 i2
  let i4 := Slice.len high
  core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3 i4

/-- [aggregate_verify::messages::first_block]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.first_block (spare : Std.Usize) : Result Std.Usize := do
  spare >>> messages.LOW

/-- [aggregate_verify::messages::rest_of]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.rest_of_loop.body
  (row : messages.Row) (low : Slice (field.E 4#usize))
  (list : messages.MessageList) (i : Std.Usize)
  (high : alloc.vec.Vec (field.E 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (sum : field.Wide 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))) × (field.Wide
    4#usize)) ((alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
    16#usize))) × (field.Wide 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tables, sum))
  | some b =>
    let (block, «from») ← messages.block_of i list b
    let (columns, tables1) ← messages.columns row tables list block
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
        4#usize)) high b
    let i1 := Slice.len block
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (field.E 4#usize)))
        columns { «end» := i1 }
    let i2 := Slice.len block
    let i3 ← «from» + i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (field.E 4#usize)) low { start := «from», «end» := i3 }
    let e1 ← field.E.dot s s1
    let sum1 ← field.Wide.add_mul sum e e1
    ok (cont (iter1, tables1, sum1))

/-- [aggregate_verify::messages::rest_of]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.rest_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : messages.Row)
  (low : Slice (field.E 4#usize)) (list : messages.MessageList) (i : Std.Usize)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (sum : field.Wide 4#usize)
  (high : alloc.vec.Vec (field.E 4#usize)) :
  Result ((alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
    16#usize))) × (field.Wide 4#usize))
  := do
  loop
    (fun (iter1, tables1, sum1) => messages.rest_of_loop.body row low list i
      high iter1 tables1 sum1)
    (iter, tables, sum)

/-- [aggregate_verify::messages::rest_of]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.rest_of
  (row : messages.Row) (low : Slice (field.E 4#usize))
  (list : messages.MessageList) (part : messages.Part)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (sum : field.Wide 4#usize) :
  Result ((alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
    16#usize))) × (field.Wide 4#usize))
  := do
  let i ← messages.first_block part.spare
  let s := alloc.vec.Vec.deref part.high
  let i1 ← messages.blocks part.spare list s
  messages.rest_of_loop { start := i, «end» := i1 } row low list part.spare
    tables sum part.high

/-- [aggregate_verify::messages::rest_portable]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.rest_portable_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))))
    (alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
    16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tables)
  | some _ =>
    let tables1 ← alloc.vec.Vec.push tables none
    ok (cont (iter1, tables1))

/-- [aggregate_verify::messages::rest_portable]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.rest_portable_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) :
  Result (alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
    16#usize)))
  := do
  loop
    (fun (iter1, tables1) => messages.rest_portable_loop0.body iter1 tables1)
    (iter, tables)

/-- [aggregate_verify::messages::rest_portable]: loop body 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.rest_portable_loop1.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (row : messages.Row) (low : Slice (field.E 4#usize))
  (lists : Slice T0) (parts : Slice messages.Part)
  (iter : core.ops.range.Range Std.Usize)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (sum : field.Wide 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array (Array (field.E 4#usize) 16#usize) 16#usize))) × (field.Wide
    4#usize)) (field.Wide 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let p ← Slice.index_usize parts c
    let t ← Slice.index_usize lists p.list
    let ml ← coreborrowBorrowT0MessageListInst.borrow t
    let p1 ← Slice.index_usize parts c
    let (tables1, sum1) ← messages.rest_of row low ml p1 tables sum
    ok (cont (iter1, tables1, sum1))

/-- [aggregate_verify::messages::rest_portable]: loop 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.rest_portable_loop1
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (row : messages.Row) (low : Slice (field.E 4#usize)) (lists : Slice T0)
  (parts : Slice messages.Part)
  (tables : alloc.vec.Vec (Option (Array (Array (field.E 4#usize) 16#usize)
  16#usize))) (sum : field.Wide 4#usize) :
  Result (field.Wide 4#usize)
  := do
  loop
    (fun (iter1, tables1, sum1) => messages.rest_portable_loop1.body
      coreborrowBorrowT0MessageListInst row low lists parts iter1 tables1 sum1)
    (iter, tables, sum)

/-- [aggregate_verify::messages::rest_portable]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.rest_portable
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (row : messages.Row) (low : Slice (field.E 4#usize))
  (lists : Slice T0) (parts : Slice messages.Part) :
  Result (field.E 4#usize)
  := do
  let tables :=
    alloc.vec.Vec.with_capacity (Option (Array (Array (field.E 4#usize)
      16#usize) 16#usize)) messages.LONG
  let sum ← field.Wide.zero 4#usize
  let tables1 ←
    messages.rest_portable_loop0 { start := 0#usize, «end» := messages.LONG }
      tables
  let i := Slice.len parts
  let sum1 ←
    messages.rest_portable_loop1 coreborrowBorrowT0MessageListInst
      { start := 0#usize, «end» := i } row low lists parts tables1 sum
  field.Wide.reduce sum1

/-- [aggregate_verify::messages::rest]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.rest
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (row : messages.Row) (low : Slice (field.E 4#usize))
  (lists : Slice T0) (parts : Slice messages.Part) :
  Result (field.E 4#usize)
  := do
  messages.rest_portable coreborrowBorrowT0MessageListInst row low lists parts

/-- [aggregate_verify::messages::pad_at]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.pad_at
  (row : messages.Row) (known : Array (Option (field.E 4#usize)) 208#usize)
  (list : messages.MessageList) (start : Std.Usize) :
  Result ((field.E 4#usize) × (Array (Option (field.E 4#usize)) 208#usize))
  := do
  let (len, _) ← messages.MessageList.run list start
  let seen ← Array.index_usize known len
  match seen with
  | none =>
    let s ← lift (Array.to_slice (Std.Array.empty Std.U64))
    let a ← padding.padded len s
    let x ← messages.Row.at row a
    let known1 ← Array.update known len (some x)
    ok (x, known1)
  | some x => ok (x, known)

/-- [aggregate_verify::messages::pad_columns]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.pad_columns_loop.body
  (row : messages.Row) (list : messages.MessageList) (block : Slice Std.Usize)
  (first : field.E 4#usize) (iter : core.ops.range.Range Std.Usize)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (columns : alloc.vec.Vec (field.E 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (field.E 4#usize)) 208#usize) × (alloc.vec.Vec (field.E 4#usize)))
    ((alloc.vec.Vec (field.E 4#usize)) × (Array (Option (field.E 4#usize))
    208#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (columns, known))
  | some r =>
    let i ← Slice.index_usize block r
    let (e, known1) ← messages.pad_at row known list i
    let e1 ← field.E.Insts.CoreOpsArithAddEE.add e first
    let columns1 ← alloc.vec.Vec.push columns e1
    ok (cont (iter1, known1, columns1))

/-- [aggregate_verify::messages::pad_columns]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.pad_columns_loop
  (iter : core.ops.range.Range Std.Usize) (row : messages.Row)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (list : messages.MessageList) (block : Slice Std.Usize)
  (first : field.E 4#usize) (columns : alloc.vec.Vec (field.E 4#usize)) :
  Result ((alloc.vec.Vec (field.E 4#usize)) × (Array (Option (field.E 4#usize))
    208#usize))
  := do
  loop
    (fun (iter1, known1, columns1) => messages.pad_columns_loop.body row list
      block first iter1 known1 columns1)
    (iter, known, columns)

/-- [aggregate_verify::messages::pad_columns]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.pad_columns
  (row : messages.Row) (known : Array (Option (field.E 4#usize)) 208#usize)
  (list : messages.MessageList) (block : Slice Std.Usize)
  (first : field.E 4#usize) :
  Result ((alloc.vec.Vec (field.E 4#usize)) × (Array (Option (field.E 4#usize))
    208#usize))
  := do
  let i := Slice.len block
  let columns := alloc.vec.Vec.with_capacity (field.E 4#usize) i
  let i1 := Slice.len block
  messages.pad_columns_loop { start := 0#usize, «end» := i1 } row known list
    block first columns

/-- [aggregate_verify::messages::pads_of]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.pads_of_loop.body
  (row : messages.Row) (low : Slice (field.E 4#usize))
  (list : messages.MessageList) (i : Std.Usize) (first : field.E 4#usize)
  (high : alloc.vec.Vec (field.E 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (sum : field.Wide 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (field.E 4#usize)) 208#usize) × (field.Wide 4#usize)) ((Array (Option
    (field.E 4#usize)) 208#usize) × (field.Wide 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (known, sum))
  | some b =>
    let (block, «from») ← messages.block_of i list b
    let (columns, known1) ← messages.pad_columns row known list block first
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.E
        4#usize)) high b
    let s := alloc.vec.Vec.deref columns
    let i1 := Slice.len block
    let i2 ← «from» + i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (field.E 4#usize)) low { start := «from», «end» := i2 }
    let e1 ← field.E.dot s s1
    let sum1 ← field.Wide.add_mul sum e e1
    ok (cont (iter1, known1, sum1))

/-- [aggregate_verify::messages::pads_of]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.pads_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : messages.Row)
  (low : Slice (field.E 4#usize)) (list : messages.MessageList) (i : Std.Usize)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (sum : field.Wide 4#usize) (first : field.E 4#usize)
  (high : alloc.vec.Vec (field.E 4#usize)) :
  Result ((Array (Option (field.E 4#usize)) 208#usize) × (field.Wide 4#usize))
  := do
  loop
    (fun (iter1, known1, sum1) => messages.pads_of_loop.body row low list i
      first high iter1 known1 sum1)
    (iter, known, sum)

/-- [aggregate_verify::messages::pads_of]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.pads_of
  (row : messages.Row) (low : Slice (field.E 4#usize))
  (list : messages.MessageList) (part : messages.Part)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (sum : field.Wide 4#usize) :
  Result ((Array (Option (field.E 4#usize)) 208#usize) × (field.Wide 4#usize))
  := do
  let (first, known1) ← messages.pad_at row known list 0#usize
  let i ← messages.first_block part.spare
  let s := alloc.vec.Vec.deref part.high
  let i1 ← messages.blocks part.spare list s
  messages.pads_of_loop { start := i, «end» := i1 } row low list part.spare
    known1 sum first part.high

/-- [aggregate_verify::messages::pads]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.pads_loop.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (row : messages.Row) (low : Slice (field.E 4#usize))
  (lists : Slice T0) (parts : Slice messages.Part)
  (iter : core.ops.range.Range Std.Usize)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (sum : field.Wide 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Option
    (field.E 4#usize)) 208#usize) × (field.Wide 4#usize)) (field.Wide 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let p ← Slice.index_usize parts c
    let t ← Slice.index_usize lists p.list
    let list ← coreborrowBorrowT0MessageListInst.borrow t
    if list.mixed
    then
      let p1 ← Slice.index_usize parts c
      let (known1, sum1) ← messages.pads_of row low list p1 known sum
      ok (cont (iter1, known1, sum1))
    else ok (cont (iter1, known, sum))

/-- [aggregate_verify::messages::pads]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.pads_loop
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (row : messages.Row) (low : Slice (field.E 4#usize)) (lists : Slice T0)
  (parts : Slice messages.Part)
  (known : Array (Option (field.E 4#usize)) 208#usize)
  (sum : field.Wide 4#usize) :
  Result (field.Wide 4#usize)
  := do
  loop
    (fun (iter1, known1, sum1) => messages.pads_loop.body
      coreborrowBorrowT0MessageListInst row low lists parts iter1 known1 sum1)
    (iter, known, sum)

/-- [aggregate_verify::messages::pads]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.pads
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (row : messages.Row) (low : Slice (field.E 4#usize))
  (lists : Slice T0) (parts : Slice messages.Part) :
  Result (field.E 4#usize)
  := do
  let known := Array.repeat 208#usize none
  let sum ← field.Wide.zero 4#usize
  let i := Slice.len parts
  let sum1 ←
    messages.pads_loop coreborrowBorrowT0MessageListInst
      { start := 0#usize, «end» := i } row low lists parts known sum
  field.Wide.reduce sum1

/-- [aggregate_verify::messages::widened]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.widened_loop.body
  (slot : alloc.vec.Vec (field.E 4#usize)) :
  Result (ControlFlow (alloc.vec.Vec (field.E 4#usize)) (alloc.vec.Vec (field.E
    4#usize)))
  := do
  let i := alloc.vec.Vec.len slot
  if i < messages.LOW
  then
    let e ← field.E.ZERO 4#usize
    let slot1 ← alloc.vec.Vec.push slot e
    ok (cont slot1)
  else ok (done slot)

/-- [aggregate_verify::messages::widened]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.widened_loop
  (slot : alloc.vec.Vec (field.E 4#usize)) :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  loop
    (fun slot1 => messages.widened_loop.body slot1)
    slot

/-- [aggregate_verify::messages::widened]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.widened
  (slot : Slice (field.E 4#usize)) :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  let slot1 ←
    alloc.slice.Slice.to_vec (field.E.Insts.CoreCloneClone 4#usize) slot
  messages.widened_loop slot1

/-- [aggregate_verify::messages::below]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.below_loop0.body
  (slot : Slice (field.E 4#usize)) (t : Std.Usize) (sum : field.E 4#usize)
  (path : field.E 4#usize) (k : Std.Usize) :
  Result (ControlFlow ((field.E 4#usize) × (field.E 4#usize) × Std.Usize)
    (field.E 4#usize))
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let e ← Slice.index_usize slot k1
    let e1 ← field.E.ONE 4#usize
    let e2 ← field.E.Insts.CoreOpsArithAddEE.add e1 e
    let low ← field.E.Insts.CoreOpsArithMulEE.mul path e2
    let i ← t >>> k1
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let sum1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign sum low
      let path1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign path low
      ok (cont (sum1, path1, k1))
    else ok (cont (sum, low, k1))
  else ok (done sum)

/-- [aggregate_verify::messages::below]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.below_loop0
  (slot : Slice (field.E 4#usize)) (t : Std.Usize) (sum : field.E 4#usize)
  (path : field.E 4#usize) (k : Std.Usize) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (sum1, path1, k1) => messages.below_loop0.body slot t sum1 path1 k1)
    (sum, path, k)

/-- [aggregate_verify::messages::below]: loop body 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.below_loop1.body
  (slot : Slice (field.E 4#usize)) (t : Std.Usize) (sum : field.E 4#usize)
  (path : field.E 4#usize) (k : Std.Usize) :
  Result (ControlFlow ((field.E 4#usize) × (field.E 4#usize) × Std.Usize)
    (field.E 4#usize))
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let e ← Slice.index_usize slot k1
    let e1 ← field.E.ONE 4#usize
    let e2 ← field.E.Insts.CoreOpsArithAddEE.add e1 e
    let low ← field.E.Insts.CoreOpsArithMulEE.mul path e2
    let i ← t >>> k1
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let sum1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign sum low
      let path1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign path low
      ok (cont (sum1, path1, k1))
    else ok (cont (sum, low, k1))
  else ok (done sum)

/-- [aggregate_verify::messages::below]: loop 1:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.below_loop1
  (slot : Slice (field.E 4#usize)) (t : Std.Usize) (sum : field.E 4#usize)
  (path : field.E 4#usize) (k : Std.Usize) :
  Result (field.E 4#usize)
  := do
  loop
    (fun (sum1, path1, k1) => messages.below_loop1.body slot t sum1 path1 k1)
    (sum, path, k)

/-- [aggregate_verify::messages::below]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.below
  (slot : Slice (field.E 4#usize)) (t : Std.Usize) :
  Result (field.E 4#usize)
  := do
  let i := Slice.len slot
  let i1 ← lift (UScalar.cast .Usize core.num.Usize.BITS)
  if i < i1
  then
    let i2 := Slice.len slot
    let i3 ← t >>> i2
    if i3 != 0#usize
    then field.E.ONE 4#usize
    else
      let k := Slice.len slot
      let sum ← field.E.ZERO 4#usize
      let path ← field.E.ONE 4#usize
      messages.below_loop0 slot t sum path k
  else
    let k := Slice.len slot
    let sum ← field.E.ZERO 4#usize
    let path ← field.E.ONE 4#usize
    messages.below_loop1 slot t sum path k

/-- [aggregate_verify::messages::value_by]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.value_by_loop.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (spare : Std.Usize) (weights : Slice (field.E 4#usize))
  (lists : Slice T0) (slot : alloc.vec.Vec (field.E 4#usize))
  (row : messages.Row) (iter : core.ops.range.Range Std.Usize)
  (sum : field.E 4#usize) (parts : alloc.vec.Vec messages.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E 4#usize) ×
    (alloc.vec.Vec messages.Part)) ((field.E 4#usize) × (alloc.vec.Vec
    messages.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, parts))
  | some c =>
    let t ← Slice.index_usize lists c
    let list ← coreborrowBorrowT0MessageListInst.borrow t
    if list.count > 0#usize
    then
      let (len, body) ← messages.MessageList.run list 0#usize
      let e ← Slice.index_usize weights c
      let s := alloc.vec.Vec.deref slot
      let i ← lift (core.num.Usize.saturating_add list.count spare)
      let e1 ← messages.below s i
      let e2 ← field.E.Insts.CoreOpsArithMulEE.mul e e1
      let a ← padding.padded len body
      let e3 ← messages.Row.at row a
      let e4 ← field.E.Insts.CoreOpsArithMulEE.mul e2 e3
      let sum1 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign sum e4
      let b ← alloc.vec.Vec.is_empty Global list.starts
      if b
      then ok (cont (iter1, sum1, parts))
      else
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            (field.E 4#usize)) slot { start := messages.LOW }
        let e5 ← Slice.index_usize weights c
        let v ← field.eq_table s1 e5
        let parts1 ←
          alloc.vec.Vec.push parts ({ list := c, spare, high := v } :
            messages.Part)
        ok (cont (iter1, sum1, parts1))
    else ok (cont (iter1, sum, parts))

/-- [aggregate_verify::messages::value_by]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.value_by_loop
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (spare : Std.Usize) (weights : Slice (field.E 4#usize)) (lists : Slice T0)
  (slot : alloc.vec.Vec (field.E 4#usize)) (row : messages.Row)
  (sum : field.E 4#usize) (parts : alloc.vec.Vec messages.Part) :
  Result ((field.E 4#usize) × (alloc.vec.Vec messages.Part))
  := do
  loop
    (fun (iter1, sum1, parts1) => messages.value_by_loop.body
      coreborrowBorrowT0MessageListInst spare weights lists slot row iter1 sum1
      parts1)
    (iter, sum, parts)

/-- [aggregate_verify::messages::value_by]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.value_by
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (spare : Std.Usize) (weights : Slice (field.E 4#usize))
  (lists : Slice T0) (slot : Slice (field.E 4#usize))
  (row : Slice (field.E 4#usize)) (portable : Bool) :
  Result (field.E 4#usize)
  := do
  let slot1 ← messages.widened slot
  let row1 ← messages.Row.new row
  let sum ← field.E.ZERO 4#usize
  let i := Slice.len weights
  let i1 := Slice.len lists
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let (sum1, parts) ←
    messages.value_by_loop coreborrowBorrowT0MessageListInst
      { start := 0#usize, «end» := i2 } spare weights lists slot1 row1 sum
      (alloc.vec.Vec.new messages.Part)
  let b ← alloc.vec.Vec.is_empty Global parts
  if b
  then ok sum1
  else
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        (field.E 4#usize)) slot1 { «end» := messages.LOW }
    let e ← field.E.ONE 4#usize
    let low ← field.eq_table s e
    let s1 := alloc.vec.Vec.deref low
    let s2 := alloc.vec.Vec.deref parts
    let padding1 ←
      messages.pads coreborrowBorrowT0MessageListInst row1 s1 lists s2
    let e1 ← field.E.Insts.CoreOpsArithAddEE.add sum1 padding1
    let e2 ←
      if portable
      then
        let s3 := alloc.vec.Vec.deref low
        let s4 := alloc.vec.Vec.deref parts
        messages.rest_portable coreborrowBorrowT0MessageListInst row1 s3 lists
          s4
      else
        let s3 := alloc.vec.Vec.deref low
        let s4 := alloc.vec.Vec.deref parts
        messages.rest coreborrowBorrowT0MessageListInst row1 s3 lists s4
    field.E.Insts.CoreOpsArithAddEE.add e1 e2

/-- [aggregate_verify::messages::value_with]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.value_with
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (spare : Std.Usize) (weights : Slice (field.E 4#usize))
  (lists : Slice T0) (slot : Slice (field.E 4#usize))
  (row : Slice (field.E 4#usize)) :
  Result (field.E 4#usize)
  := do
  messages.value_by coreborrowBorrowT0MessageListInst spare weights lists slot
    row false

/-- [aggregate_verify::messages::table_with]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.table_with
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (spare : Std.Usize) (st : layout.Stack)
  (ln : Std.Usize) (lists : Slice T0) (of : Slice Std.Usize)
  (p : Slice (field.E 4#usize)) :
  Result (Option (field.E 4#usize))
  := do
  let i := Slice.len of
  let i1 ← 1#usize <<< messages.LEAF
  if i > i1
  then ok none
  else
    let i2 := Slice.len lists
    let b ← messages.named of i2
    if b
    then
      let o ← messages.table_by st ln of p
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue t =>
        let (weights, slot, row) := t
        let s ← lift (Array.to_slice weights)
        let s1 := alloc.vec.Vec.deref row
        let e ←
          messages.value_with coreborrowBorrowT0MessageListInst spare s lists
            slot s1
        ok (some e)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (field.E 4#usize) residual
    else ok none

/-- [aggregate_verify::messages::meets]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.meets
  (spare : Std.Usize) (lists : Slice forms.two_layer.Picked)
  (pool : Slice api.message.Message)
  (given : Array (alloc.vec.Vec Std.Usize) 4#usize) (ln : Std.Usize)
  (p : Slice (field.E 4#usize)) :
  Result (Option Bool)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 0#usize, 1#usize, 2#usize, 3#usize ]))
  let o ←
    messages.table_with
      forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList spare
      messages.TIE_STACK ln lists s p
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← messages.table_plain spare pool given ln p
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← field.E.Insts.CoreCmpPartialEqE.eq val val1
      ok (some b)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Bool residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Bool residual

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::ended]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.ended
  (self : messages.MessageList) : Result messages.MessageList := do
  let i := alloc.vec.Vec.len self.starts
  if i > 0#usize
  then
    let i1 ← i - 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts i1
    if i2 = 0#usize
    then ok { self with count := i, starts := (alloc.vec.Vec.new Std.Usize) }
    else ok { self with count := i }
  else ok { self with count := i }

/-- [aggregate_verify::messages::MOST]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.MOST : Result Std.U64 := do let i ← 1#u64 <<< 16#i32
                                                                 i - 1#u64

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::same]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.MessageList.same_loop.body
  (old : Slice Std.U64) (new : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let i1 ← Slice.index_usize old i
    let i2 ← Slice.index_usize new i
    if i1 != i2
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::same]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.MessageList.same_loop
  (iter : core.ops.range.Range Std.Usize) (old : Slice Std.U64)
  (new : Slice Std.U64) :
  Result Bool
  := do
  loop
    (fun iter1 => messages.MessageList.same_loop.body old new iter1)
    iter

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::same]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.same
  (self : messages.MessageList) (s : Std.Usize) («at» : Std.Usize)
  (len : Std.Usize) :
  Result Bool
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.code s
  let i1 ← i >>> 16#i32
  let i2 ← lift (UScalar.cast .U64 len)
  if i1 != i2
  then ok false
  else
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.code s
    let i4 ← messages.MOST
    let i5 ← lift (i3 &&& i4)
    let i6 ← messages.MOST
    if i5 >= i6
    then ok false
    else
      let i7 ← s + 1#usize
      let old ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) self.code { start := i7, «end» := «at» }
      let i8 ← «at» + 1#usize
      let new ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U64) self.code { start := i8 }
      let i9 := Slice.len old
      let i10 := Slice.len new
      let i11 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i9 i10
      messages.MessageList.same_loop { start := 0#usize, «end» := i11 } old new

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::push]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.push
  (self : messages.MessageList) (len : Std.Usize) (words : Slice Std.U64)
  (room : Std.Usize) :
  Result messages.MessageList
  := do
  let «at» := alloc.vec.Vec.len self.code
  let n ← core.num.Usize.div_ceil len 8#usize
  let v ←
    if «at» = 0#usize
    then
      do
      let i ← 1#usize + n
      let i1 ← room * i
      let i2 ← i1 + messages.WORDS
      alloc.vec.Vec.reserve Global self.code i2
    else ok self.code
  let i ← lift (UScalar.cast .U64 len)
  let i1 ← i <<< 16#i32
  let i2 ← 1#u64 + i1
  let v1 ← alloc.vec.Vec.push v i2
  let v2 ←
    if n <= 8#usize
    then
      let i3 := Slice.len words
      if i3 >= 8#usize
      then
        do
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) words
            { «end» := 8#usize }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s
      else
        let i4 := Slice.len words
        if i4 >= messages.LONG
        then
          do
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) words
              { «end» := messages.LONG }
          alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s
        else alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 words
    else
      let i3 := Slice.len words
      if i3 >= messages.LONG
      then
        do
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) words
            { «end» := messages.LONG }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s
      else alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 words
  let i3 ← «at» + 1#usize
  let i4 ← i3 + n
  let v3 ← alloc.vec.Vec.truncate Global v2 i4
  let b ← core.num.Usize.is_multiple_of len 8#usize
  let v4 ←
    if b
    then ok v3
    else
      do
      let i5 := alloc.vec.Vec.len v3
      let last ← i5 - 1#usize
      let i6 ← len % 8#usize
      let i7 ← 8#usize * i6
      let i8 ← 1#u64 <<< i7
      let i9 ← i8 - 1#u64
      let (i10, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v3 last
      let i11 ← lift (i10 &&& i9)
      ok (index_mut_back i11)
  let seen := alloc.vec.Vec.len self.starts
  if seen > 0#usize
  then
    let i5 ← seen - 1#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts i5
    let b1 ← messages.MessageList.same { self with code := v4 } i6 «at» len
    if b1
    then
      let i7 ← seen - 1#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.starts i7
      let v5 ← alloc.vec.Vec.truncate Global v4 «at»
      let (i8, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v5 s
      let i9 ← i8 + 1#u64
      let v6 ← alloc.vec.Vec.push self.starts s
      let v7 := index_mut_back i9
      ok { self with code := v7, starts := v6 }
    else
      let i7 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize self.most n
      let b2 : Bool ←
        if self.mixed
        then ok true
        else
          do
          let i8 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
              v4 0#usize
          let i9 ← i8 >>> 16#i32
          let i10 ← lift (UScalar.cast .U64 len)
          ok (i9 != i10)
      let v5 ← alloc.vec.Vec.push self.starts «at»
      ok { self with code := v4, starts := v5, most := i7, mixed := b2 }
  else
    let i5 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize self.most n
    let b1 : Bool ←
      if self.mixed
      then ok true
      else
        do
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            v4 0#usize
        let i7 ← i6 >>> 16#i32
        let i8 ← lift (UScalar.cast .U64 len)
        ok (i7 != i8)
    let v5 ← alloc.vec.Vec.push self.starts «at»
    ok { self with code := v4, starts := v5, most := i5, mixed := b1 }

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::add]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.add
  (self : messages.MessageList) (m : api.message.Message) (room : Std.Usize) :
  Result messages.MessageList
  := do
  let s ← api.message.Message.impl.mprime m
  let i := Slice.len s
  let a ← api.message.Message.impl.words m
  let s1 ← lift (Array.to_slice a)
  messages.MessageList.push self i s1 room

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::open]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.open
  (room : Std.Usize) : Result messages.MessageList := do
  let v := alloc.vec.Vec.with_capacity Std.Usize room
  ok
    {
      count := 0#usize,
      code := (alloc.vec.Vec.new Std.U64),
      starts := v,
      most := 0#usize,
      mixed := false
    }

/-- [aggregate_verify::messages::listed]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.listed_loop.body
  (pool : Slice api.message.Message) («at» : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (l : messages.MessageList) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × messages.MessageList)
    messages.MessageList)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done l)
  | some i =>
    let i1 ← Slice.index_usize «at» i
    let m ← Slice.index_usize pool i1
    let i2 := Slice.len «at»
    let l1 ← messages.MessageList.add l m i2
    ok (cont (iter1, l1))

/-- [aggregate_verify::messages::listed]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.listed_loop
  (iter : core.ops.range.Range Std.Usize) (pool : Slice api.message.Message)
  («at» : Slice Std.Usize) (l : messages.MessageList) :
  Result messages.MessageList
  := do
  loop
    (fun (iter1, l1) => messages.listed_loop.body pool «at» iter1 l1)
    (iter, l)

/-- [aggregate_verify::messages::listed]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.listed
  (pool : Slice api.message.Message) («at» : Slice Std.Usize) :
  Result messages.MessageList
  := do
  let i := Slice.len «at»
  let l ← messages.MessageList.open i
  let i1 := Slice.len «at»
  let l1 ← messages.listed_loop { start := 0#usize, «end» := i1 } pool «at» l
  messages.MessageList.ended l1

/-- [aggregate_verify::messages::picked_of]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.picked_of
  (pool : Slice api.message.Message) («at» : Slice Std.Usize) :
  Result forms.two_layer.Picked
  := do
  let ml ← messages.listed pool «at»
  ok (forms.two_layer.Picked.Own ml)

/-- [aggregate_verify::messages::meets_fixed]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.meets_fixed
  (spare : Std.Usize) (four : Slice api.message.Message)
  (fixed : Array (alloc.vec.Vec Std.Usize) 4#usize) (ln : Std.Usize)
  (p : Slice (field.E 4#usize)) :
  Result (Option Bool)
  := do
  let v ← Array.index_usize fixed 0#usize
  let s := alloc.vec.Vec.deref v
  let p1 ← messages.picked_of four s
  let v1 ← Array.index_usize fixed 1#usize
  let s1 := alloc.vec.Vec.deref v1
  let p2 ← messages.picked_of four s1
  let v2 ← Array.index_usize fixed 2#usize
  let s2 := alloc.vec.Vec.deref v2
  let p3 ← messages.picked_of four s2
  let v3 ← Array.index_usize fixed 3#usize
  let s3 := alloc.vec.Vec.deref v3
  let p4 ← messages.picked_of four s3
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ p1, p2, p3, p4 ]))
  messages.meets spare s4 four fixed ln p

/-- [aggregate_verify::messages::upto]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.upto_loop.body
  (pool : Slice api.message.Message) (most : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let m ← Slice.index_usize pool i
    let s ← api.message.Message.impl.mprime m
    let len := Slice.len s
    if len >= 48#usize
    then
      if len <= most
      then let at1 ← alloc.vec.Vec.push «at» i
           ok (cont (iter1, at1))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [aggregate_verify::messages::upto]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.upto_loop
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.Usize)
  (pool : Slice api.message.Message) (most : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, at1) => messages.upto_loop.body pool most iter1 at1)
    (iter, «at»)

/-- [aggregate_verify::messages::upto]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.upto
  («at» : alloc.vec.Vec Std.Usize) (pool : Slice api.message.Message)
  (most : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len pool
  messages.upto_loop { start := 0#usize, «end» := i } «at» pool most

/-- [aggregate_verify::messages::MADE]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.MADE : Std.Usize := 133#usize

/-- [aggregate_verify::messages::full]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.full_loop.body
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ← i % 13#usize
    let back ← if i1 < 3#usize
               then i % 13#usize
               else ok 0#usize
    let i2 ← i - back
    let i3 ← i2 % messages.MADE
    let at1 ← alloc.vec.Vec.push «at» i3
    ok (cont (iter1, at1))

/-- [aggregate_verify::messages::full]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.full_loop
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, at1) => messages.full_loop.body iter1 at1)
    (iter, «at»)

/-- [aggregate_verify::messages::full]:
    Source: 'aggregate/verify/src/messages.rs' -/
@[reducible]
def _root_.aggregate_verify.messages.full
  (indices : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  messages.full_loop { start := 0#usize, «end» := indices } (alloc.vec.Vec.new
    Std.Usize)

/-- [aggregate_verify::messages::LENGTHS]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.LENGTHS : Array Std.Usize 7#usize :=
  Array.make 7#usize [
    48#usize, 207#usize, 63#usize, 64#usize, 71#usize, 72#usize, 2#usize
    ]

/-- [aggregate_verify::messages::counting]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.counting
  (bytes1 : Array Std.U8 340#usize) («from» : Std.Usize) (len : Std.Usize) :
  Result (Option api.message.Message)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i ← «from» + len
  let i1 ← i - 2#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes1
      { start := «from», «end» := i1 }
  let r ← api.message.Message.new s s1
  core.result.Result.ok r

/-- [aggregate_verify::messages::made]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.made_loop.body
  (bytes1 : Array Std.U8 340#usize) (iter : core.ops.range.Range Std.Usize)
  (pool : alloc.vec.Vec api.message.Message) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    api.message.Message)) (Option (alloc.vec.Vec api.message.Message)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some pool))
  | some i =>
    let i1 ← i % 7#usize
    let i2 ← Array.index_usize messages.LENGTHS i1
    let o1 ← messages.counting bytes1 i i2
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let pool1 ← alloc.vec.Vec.push pool val
      ok (cont (iter1, pool1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec api.message.Message) residual
      ok (done o2)

/-- [aggregate_verify::messages::made]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.made_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Array Std.U8 340#usize)
  (pool : alloc.vec.Vec api.message.Message) :
  Result (Option (alloc.vec.Vec api.message.Message))
  := do
  loop
    (fun (iter1, pool1) => messages.made_loop.body bytes1 iter1 pool1)
    (iter, pool)

/-- [aggregate_verify::messages::made]:
    Source: 'aggregate/verify/src/messages.rs' -/
@[reducible]
def _root_.aggregate_verify.messages.made
  (bytes1 : Array Std.U8 340#usize) :
  Result (Option (alloc.vec.Vec api.message.Message))
  := do
  messages.made_loop { start := 0#usize, «end» := messages.MADE } bytes1
    (alloc.vec.Vec.new api.message.Message)

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::one]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.one
  (m : api.message.Message) (count : Std.Usize) :
  Result messages.MessageList
  := do
  let l ← messages.MessageList.open 1#usize
  let l1 ←
    if count > 0#usize
    then
      do
      let l2 ← messages.MessageList.add l m 1#usize
      let i ← lift (UScalar.cast .U64 count)
      let i1 ← messages.MOST
      let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i i1
      let i3 ← i2 - 1#u64
      let (i4, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          l2.code 0#usize
      let i5 ← i4 + i3
      let v := index_mut_back i5
      ok { l2 with code := v }
    else ok l
  let l2 ← messages.MessageList.ended l1
  ok { l2 with count }

/-- [aggregate_verify::messages::meets_full]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.meets_full
  (spare : Std.Usize) (bytes1 : Array Std.U8 340#usize) (ln : Std.Usize)
  (p : Slice (field.E 4#usize)) :
  Result (Option Bool)
  := do
  let o ← messages.made bytes1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 1#usize <<< ln
    let o1 ← lift (Usize.checked_sub i spare)
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ← messages.full val1
      let s ← lift (Array.to_slice (Array.make 1#usize [ 4#usize ]))
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
      let s1 := alloc.vec.Vec.deref val
      let v2 ← messages.upto v1 s1 64#usize
      let s2 := alloc.vec.Vec.deref val
      let v3 ← messages.upto (alloc.vec.Vec.new Std.Usize) s2 48#usize
      let a := Array.repeat 77#usize 1#usize
      let s3 ← lift (Array.to_slice a)
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s3
      let m ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          api.message.Message) val 1#usize
      let ml ← messages.MessageList.one m 77#usize
      let s4 := alloc.vec.Vec.deref val
      let v5 ← Array.index_usize (Array.make 4#usize [ v, v2, v3, v4 ]) 0#usize
      let s5 := alloc.vec.Vec.deref v5
      let p1 ← messages.picked_of s4 s5
      let s6 := alloc.vec.Vec.deref val
      let v6 ← Array.index_usize (Array.make 4#usize [ v, v2, v3, v4 ]) 1#usize
      let s7 := alloc.vec.Vec.deref v6
      let p2 ← messages.picked_of s6 s7
      let s8 := alloc.vec.Vec.deref val
      let v7 ← Array.index_usize (Array.make 4#usize [ v, v2, v3, v4 ]) 2#usize
      let s9 := alloc.vec.Vec.deref v7
      let p3 ← messages.picked_of s8 s9
      let s10 ←
        lift (Array.to_slice
          (Array.make 4#usize [ p1, p2, p3, forms.two_layer.Picked.Own ml ]))
      let s11 := alloc.vec.Vec.deref val
      messages.meets spare s10 s11 (Array.make 4#usize [ v, v2, v3, v4 ]) ln p
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Bool residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Bool residual

/-- [aggregate_verify::messages::fixed_places]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.fixed_places
  : Result (Array (alloc.vec.Vec Std.Usize) 4#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 0#usize, 0#usize, 1#usize, 0#usize ]))
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 2#usize, 3#usize ]))
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ 1#usize ]))
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s2
  let s3 ←
    lift (Array.to_slice (Array.make 3#usize [ 3#usize, 0#usize, 0#usize ]))
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s3
  ok (Array.make 4#usize [ v, v1, v2, v3 ])

/-- [aggregate_verify::messages::fixed_pool]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.fixed_pool
  (bytes1 : Array Std.U8 340#usize) :
  Result (Option (Array api.message.Message 4#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 97#u8, 98#u8 ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 120#u8 ]))
  let r ← api.message.Message.new s s1
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← messages.counting bytes1 0#usize 71#usize
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← messages.counting bytes1 0#usize 72#usize
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let o3 ← messages.counting bytes1 0#usize 207#usize
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (some (Array.make 4#usize [ val, val1, val2, val3 ]))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (Array api.message.Message 4#usize) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (Array api.message.Message 4#usize) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Array api.message.Message 4#usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array api.message.Message 4#usize) residual

/-- [aggregate_verify::messages::coordinate]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.coordinate (i : Std.U64) : Result (field.E 4#usize) := do
  if i >= 19#u64
  then
    if i < 22#u64
    then let a := Array.repeat 4#usize 0#u64
         ok a
    else
      if i >= 40#u64
      then
        if i < 43#u64
        then let a := Array.repeat 4#usize 0#u64
             ok a
        else
          if i = 48#u64
          then ok (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])
          else
            let i1 ← 4#u64 * i
            let i2 ← i1 + 2#u64
            let i3 ← 4#u64 * i
            let i4 ← i3 + 3#u64
            let i5 ← 4#u64 * i
            let i6 ← i5 + 4#u64
            let i7 ← 4#u64 * i
            let i8 ← i7 + 5#u64
            ok (Array.make 4#usize [ i2, i4, i6, i8 ])
      else
        if i = 48#u64
        then ok (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])
        else
          let i1 ← 4#u64 * i
          let i2 ← i1 + 2#u64
          let i3 ← 4#u64 * i
          let i4 ← i3 + 3#u64
          let i5 ← 4#u64 * i
          let i6 ← i5 + 4#u64
          let i7 ← 4#u64 * i
          let i8 ← i7 + 5#u64
          ok (Array.make 4#usize [ i2, i4, i6, i8 ])
  else
    if i >= 40#u64
    then
      if i < 43#u64
      then let a := Array.repeat 4#usize 0#u64
           ok a
      else
        if i = 48#u64
        then ok (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])
        else
          let i1 ← 4#u64 * i
          let i2 ← i1 + 2#u64
          let i3 ← 4#u64 * i
          let i4 ← i3 + 3#u64
          let i5 ← 4#u64 * i
          let i6 ← i5 + 4#u64
          let i7 ← 4#u64 * i
          let i8 ← i7 + 5#u64
          ok (Array.make 4#usize [ i2, i4, i6, i8 ])
    else
      if i = 48#u64
      then ok (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])
      else
        let i1 ← 4#u64 * i
        let i2 ← i1 + 2#u64
        let i3 ← 4#u64 * i
        let i4 ← i3 + 3#u64
        let i5 ← 4#u64 * i
        let i6 ← i5 + 4#u64
        let i7 ← 4#u64 * i
        let i8 ← i7 + 5#u64
        ok (Array.make 4#usize [ i2, i4, i6, i8 ])

/-- [aggregate_verify::messages::tie_point]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.tie_point_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec (field.E 4#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E 4#usize))) (alloc.vec.Vec (field.E 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 i)
    let e ← messages.coordinate i1
    let p1 ← alloc.vec.Vec.push p e
    ok (cont (iter1, p1))

/-- [aggregate_verify::messages::tie_point]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.tie_point_loop
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec (field.E 4#usize))
  :
  Result (alloc.vec.Vec (field.E 4#usize))
  := do
  loop
    (fun (iter1, p1) => messages.tie_point_loop.body iter1 p1)
    (iter, p)

/-- [aggregate_verify::messages::tie_point]:
    Source: 'aggregate/verify/src/messages.rs' -/
@[reducible]
def _root_.aggregate_verify.messages.tie_point : Result (alloc.vec.Vec (field.E 4#usize)) := do
  messages.tie_point_loop { start := 0#usize, «end» := 49#usize }
    (alloc.vec.Vec.new (field.E 4#usize))

/-- [aggregate_verify::messages::flat]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.flat_loop.body
  (all : Slice (Array Std.U64 7#usize)) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let a ← Slice.index_usize all i
    let s ← lift (Array.to_slice a)
    let words1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words s
    ok (cont (iter1, words1))

/-- [aggregate_verify::messages::flat]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.flat_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (Array Std.U64 7#usize))
  (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => messages.flat_loop.body all iter1 words1)
    (iter, words)

/-- [aggregate_verify::messages::flat]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.flat
  (all : Slice (Array Std.U64 7#usize)) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len all
  messages.flat_loop { start := 0#usize, «end» := i } all (alloc.vec.Vec.new
    Std.U64)

/-- [aggregate_verify::messages::TIE_SALT]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.TIE_SALT : Array Std.U64 7#usize :=
  Array.make 7#usize [
    506097522914230528#u64, 1084818905618843912#u64, 1663540288323457296#u64,
    2242261671028070680#u64, 2820983053732684064#u64, 3399704436437297440#u64,
    3978425819141910832#u64
    ]

/-- [aggregate_verify::messages::DIGEST]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.DIGEST : Result Std.Usize := shake.hw 4#usize

/-- [aggregate_verify::messages::digest_in]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.digest_in_loop.body
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.U64 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    7#usize)) (Array Std.U64 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let a ← Array.index_usize s i
    let i1 ← Array.index_usize a k
    let a1 ← Array.update d i i1
    ok (cont (iter1, a1))

/-- [aggregate_verify::messages::digest_in]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.digest_in_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (d : Array Std.U64 7#usize) :
  Result (Array Std.U64 7#usize)
  := do
  loop
    (fun (iter1, d1) => messages.digest_in_loop.body s k iter1 d1)
    (iter, d)

/-- [aggregate_verify::messages::digest_in]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.digest_in
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize) :
  Result (Array Std.U64 7#usize)
  := do
  let d := Array.repeat 7#usize 0#u64
  let i ← messages.DIGEST
  messages.digest_in_loop { start := 0#usize, «end» := i } s k d

/-- [aggregate_verify::messages::take_digests]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.take_digests_loop.body
  (s : Array (Array Std.U64 8#usize) 25#usize)
  (calls : Array Std.Usize 4#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U64 7#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    7#usize) 4#usize)) (Array (Array Std.U64 7#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Array.index_usize calls k
    let i1 ← t + 1#usize
    if i = i1
    then
      let a ← messages.digest_in s k
      let a1 ← Array.update out k a
      ok (cont (iter1, a1))
    else ok (cont (iter1, out))

/-- [aggregate_verify::messages::take_digests]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.take_digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize)
  (calls : Array Std.Usize 4#usize) (t : Std.Usize)
  (out : Array (Array Std.U64 7#usize) 4#usize) :
  Result (Array (Array Std.U64 7#usize) 4#usize)
  := do
  loop
    (fun (iter1, out1) => messages.take_digests_loop.body s calls t iter1 out1)
    (iter, out)

/-- [aggregate_verify::messages::take_digests]:
    Source: 'aggregate/verify/src/messages.rs' -/
@[reducible]
def _root_.aggregate_verify.messages.take_digests
  (s : Array (Array Std.U64 8#usize) 25#usize)
  (calls : Array Std.Usize 4#usize) (t : Std.Usize)
  (out : Array (Array Std.U64 7#usize) 4#usize) :
  Result (Array (Array Std.U64 7#usize) 4#usize)
  := do
  messages.take_digests_loop { start := 0#usize, «end» := 4#usize } s calls t
    out

/-- [aggregate_verify::messages::put]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.put_loop.body
  (k : Std.Usize) (words : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 25#usize)) (Array (Array Std.U64 8#usize) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Slice.index_usize words i
    let (a, index_mut_back) ← Array.index_mut_usize s i
    let a1 ← Array.update a k i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [aggregate_verify::messages::put]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.put_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (words : Slice Std.U64) :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  loop
    (fun (iter1, s1) => messages.put_loop.body k words iter1 s1)
    (iter, s)

/-- [aggregate_verify::messages::put]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.put
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (words : Slice Std.U64) :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  let i := Slice.len words
  messages.put_loop { start := 0#usize, «end» := i } s k words

/-- [aggregate_verify::messages::counted_block]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.counted_block
  (code : Slice Std.U64) : Result (Array Std.U64 16#usize) := do
  let words := Array.repeat 16#usize 0#u64
  let i := Slice.len code
  let i1 ← inner_hash.MSG - 1#usize
  let n ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let i2 := Slice.len code
  let i3 ← lift (UScalar.cast .U64 i2)
  let words1 ← Array.update words 0#usize i3
  let i4 ← 1#usize + n
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) words1
      { start := 1#usize, «end» := i4 }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) code { «end» := n }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (index_mut_back s2)

/-- [aggregate_verify::messages::block]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.block
  (code : Slice Std.U64) (t : Std.Usize) :
  Result (Array Std.U64 16#usize)
  := do
  if t = 0#usize
  then messages.counted_block code
  else
    let words := Array.repeat 16#usize 0#u64
    let i ← inner_hash.MSG * t
    let «from» ← i - 1#usize
    let i1 ← «from» + inner_hash.MSG
    let i2 := Slice.len code
    if i1 <= i2
    then
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut words)
      let i3 ← «from» + inner_hash.MSG
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) code
          { start := «from», «end» := i3 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      ok (to_slice_mut_back s2)
    else
      let i3 := Slice.len code
      if «from» < i3
      then
        let i4 := Slice.len code
        let i5 ← i4 - «from»
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) words
            { «end» := i5 }
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) code
            { start := «from» }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
        ok (index_mut_back s2)
      else ok words

/-- [aggregate_verify::messages::put_blocks]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.put_blocks_loop.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (four : Slice T0) (calls : Array Std.Usize 4#usize)
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (live : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 25#usize) × Std.U8) (Std.U8 × (Array (Array Std.U64 8#usize)
    25#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (live, s))
  | some k =>
    let i ← Array.index_usize calls k
    if i > t
    then
      let t1 ← Slice.index_usize four k
      let ml ← coreborrowBorrowT0MessageListInst.borrow t1
      let s1 := alloc.vec.Vec.deref ml.code
      let a ← messages.block s1 t
      let s2 ← lift (Array.to_slice a)
      let s3 ← messages.put s k s2
      let i1 ← 1#u8 <<< k
      let live1 ← lift (live ||| i1)
      ok (cont (iter1, s3, live1))
    else ok (cont (iter1, s, live))

/-- [aggregate_verify::messages::put_blocks]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.put_blocks_loop
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (four : Slice T0)
  (calls : Array Std.Usize 4#usize) (t : Std.Usize) (live : Std.U8) :
  Result (Std.U8 × (Array (Array Std.U64 8#usize) 25#usize))
  := do
  loop
    (fun (iter1, s1, live1) => messages.put_blocks_loop.body
      coreborrowBorrowT0MessageListInst four calls t iter1 s1 live1)
    (iter, s, live)

/-- [aggregate_verify::messages::put_blocks]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.put_blocks
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (s : Array (Array Std.U64 8#usize) 25#usize)
  (four : Slice T0) (calls : Array Std.Usize 4#usize) (t : Std.Usize) :
  Result (Std.U8 × (Array (Array Std.U64 8#usize) 25#usize))
  := do
  let i := Slice.len four
  messages.put_blocks_loop coreborrowBorrowT0MessageListInst
    { start := 0#usize, «end» := i } s four calls t 0#u8

/-- [aggregate_verify::messages::MESSAGE_DIGEST]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.MESSAGE_DIGEST : Std.U64 := 41#u64

/-- [aggregate_verify::messages::TAG]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.TAG : Std.U64 := 1#u64

/-- [aggregate_verify::messages::started]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.started
  (salt : Array Std.U64 7#usize) (l : messages.MessageList) :
  Result (Option ((Array Std.U64 25#usize) × Std.Usize))
  := do
  let r ←
    inner_hash.iv_salted messages.TAG messages.MESSAGE_DIGEST 0#usize salt
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len l.code
    let i1 ← i / inner_hash.MSG
    let i2 ← i1 + 1#usize
    ok (some (val, i2))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U64 25#usize) × Std.Usize) residual

/-- [aggregate_verify::messages::started_four]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.started_four_loop.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (salt : Array Std.U64 7#usize) (four : Slice T0)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize)
  (calls : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 25#usize) × (Array Std.Usize 4#usize)) (Option ((Array (Array
    Std.U64 8#usize) 25#usize) × (Array Std.Usize 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some (s, calls)))
  | some k =>
    let t ← Slice.index_usize four k
    let ml ← coreborrowBorrowT0MessageListInst.borrow t
    let o1 ← messages.started salt ml
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (iv, n) := val
      let s1 ← lift (Array.to_slice iv)
      let s2 ← messages.put s k s1
      let a ← Array.update calls k n
      ok (cont (iter1, s2, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((Array (Array Std.U64 8#usize) 25#usize) × (Array Std.Usize
          4#usize)) residual
      ok (done o2)

/-- [aggregate_verify::messages::started_four]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.started_four_loop
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (salt : Array Std.U64 7#usize) (four : Slice T0)
  (s : Array (Array Std.U64 8#usize) 25#usize)
  (calls : Array Std.Usize 4#usize) :
  Result (Option ((Array (Array Std.U64 8#usize) 25#usize) × (Array Std.Usize
    4#usize)))
  := do
  loop
    (fun (iter1, s1, calls1) => messages.started_four_loop.body
      coreborrowBorrowT0MessageListInst salt four iter1 s1 calls1)
    (iter, s, calls)

/-- [aggregate_verify::messages::started_four]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.started_four
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (salt : Array Std.U64 7#usize) (four : Slice T0) :
  Result (Option ((Array (Array Std.U64 8#usize) 25#usize) × (Array Std.Usize
    4#usize)))
  := do
  let a := Array.repeat 8#usize 0#u64
  let s := Array.repeat 25#usize a
  let calls := Array.repeat 4#usize 0#usize
  let i := Slice.len four
  messages.started_four_loop coreborrowBorrowT0MessageListInst
    { start := 0#usize, «end» := i } salt four s calls

/-- [aggregate_verify::messages::ROUNDS]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.messages.ROUNDS : Std.Usize := 12#usize

/-- [aggregate_verify::messages::digest_four]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.digest_four_loop.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (four : Slice T0) (calls : Array Std.Usize 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize)
  (out : Array (Array Std.U64 7#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 25#usize) × (Array (Array Std.U64 7#usize) 4#usize)) (Array (Array
    Std.U64 7#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (live, s1) ←
      messages.put_blocks coreborrowBorrowT0MessageListInst s four calls t
    let a := Array.repeat 8#usize 0#u64
    let s2 ← Array.update s1 inner_hash.MSG a
    let s3 ← keccak.permute_four s2 live messages.ROUNDS
    let out1 ← messages.take_digests s3 calls t out
    ok (cont (iter1, s3, out1))

/-- [aggregate_verify::messages::digest_four]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.digest_four_loop
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (four : Slice T0) (s : Array (Array Std.U64 8#usize) 25#usize)
  (calls : Array Std.Usize 4#usize)
  (out : Array (Array Std.U64 7#usize) 4#usize) :
  Result (Array (Array Std.U64 7#usize) 4#usize)
  := do
  loop
    (fun (iter1, s1, out1) => messages.digest_four_loop.body
      coreborrowBorrowT0MessageListInst four calls iter1 s1 out1)
    (iter, s, out)

/-- [aggregate_verify::messages::digest_four]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.digest_four
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (salt : Array Std.U64 7#usize) (four : Slice T0) :
  Result (Option (Array (Array Std.U64 7#usize) 4#usize))
  := do
  let o ← messages.started_four coreborrowBorrowT0MessageListInst salt four
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, calls) := val
    let a := Array.repeat 7#usize 0#u64
    let out := Array.repeat 4#usize a
    let i ← Array.index_usize calls 0#usize
    let i1 ← Array.index_usize calls 1#usize
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i i1
    let i3 ← Array.index_usize calls 2#usize
    let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 i3
    let i5 ← Array.index_usize calls 3#usize
    let i6 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i4 i5
    let out1 ←
      messages.digest_four_loop coreborrowBorrowT0MessageListInst
        { start := 0#usize, «end» := i6 } four s calls out
    ok (some out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array (Array Std.U64 7#usize) 4#usize) residual

/-- [aggregate_verify::messages::digest_one]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.digest_one_loop.body
  (l : messages.MessageList) (iter : core.ops.range.Range Std.Usize)
  (s : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some t =>
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) s
        { «end» := inner_hash.MSG }
    let s2 := alloc.vec.Vec.deref l.code
    let a ← messages.block s2 t
    let s3 ← lift (Array.to_slice a)
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s3
    let s5 := index_mut_back s4
    let s6 ← Array.update s5 inner_hash.MSG 0#u64
    let s7 ← keccak.permute_one s6 messages.ROUNDS
    ok (cont (iter1, s7))

/-- [aggregate_verify::messages::digest_one]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.digest_one_loop
  (iter : core.ops.range.Range Std.Usize) (l : messages.MessageList)
  (s : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, s1) => messages.digest_one_loop.body l iter1 s1)
    (iter, s)

/-- [aggregate_verify::messages::digest_one]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.digest_one
  (salt : Array Std.U64 7#usize) (l : messages.MessageList) :
  Result (Option (Array Std.U64 7#usize))
  := do
  let o ← messages.started salt l
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, calls) := val
    let s1 ← messages.digest_one_loop { start := 0#usize, «end» := calls } l s
    let d := Array.repeat 7#usize 0#u64
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut d)
    let i ← messages.DIGEST
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) s1
        { «end» := i }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s2 s3
    let d1 := to_slice_mut_back s4
    ok (some d1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U64 7#usize) residual

/-- [aggregate_verify::messages::digests]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.digests_loop.body
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (salt : Array Std.U64 7#usize) (leaves : Slice T0)
  (out : alloc.vec.Vec (Array Std.U64 7#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U64 7#usize)) × Std.Usize)
    (Option (alloc.vec.Vec (Array Std.U64 7#usize))))
  := do
  let i := Slice.len leaves
  if «at» < i
  then
    let i1 := Slice.len leaves
    let i2 ← i1 - «at»
    let n ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 4#usize
    if n = 1#usize
    then
      let t ← Slice.index_usize leaves «at»
      let ml ← coreborrowBorrowT0MessageListInst.borrow t
      let o ← messages.digest_one salt ml
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let out1 ← alloc.vec.Vec.push out val
        let at1 ← «at» + n
        ok (cont (out1, at1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec (Array Std.U64 7#usize)) residual
        ok (done o1)
    else
      let i3 ← «at» + n
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice T0) leaves
          { start := «at», «end» := i3 }
      let o ← messages.digest_four coreborrowBorrowT0MessageListInst salt s
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64
            7#usize))) val { «end» := n }
        let out1 ←
          alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 7#usize
            core.clone.CloneU64) out s1
        let at1 ← «at» + n
        ok (cont (out1, at1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec (Array Std.U64 7#usize)) residual
        ok (done o1)
  else ok (done (some out))

/-- [aggregate_verify::messages::digests]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.digests_loop
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (salt : Array Std.U64 7#usize) (leaves : Slice T0)
  (out : alloc.vec.Vec (Array Std.U64 7#usize)) («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec (Array Std.U64 7#usize)))
  := do
  loop
    (fun (out1, at1) => messages.digests_loop.body
      coreborrowBorrowT0MessageListInst salt leaves out1 at1)
    (out, «at»)

/-- [aggregate_verify::messages::digests]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.digests
  {T0 : Type} (coreborrowBorrowT0MessageListInst : core.borrow.Borrow T0
  messages.MessageList) (salt : Array Std.U64 7#usize) (leaves : Slice T0) :
  Result (Option (alloc.vec.Vec (Array Std.U64 7#usize)))
  := do
  let i := Slice.len leaves
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 7#usize) i
  messages.digests_loop coreborrowBorrowT0MessageListInst salt leaves out
    0#usize

/-- [aggregate_verify::messages::gives]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.gives
  (lists : Slice forms.two_layer.Picked) (want : Slice (Array Std.U64 7#usize))
  :
  Result (Option Bool)
  := do
  let o ←
    messages.digests forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList
      messages.TIE_SALT lists
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let got ← messages.flat s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64)
        got ()
    let v ← messages.flat want
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64) v
        ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 s1 s2
    ok (some b)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Bool residual

/-- [aggregate_verify::messages::TIE_DIGESTS]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.TIE_DIGESTS : Array (Array Std.U64 7#usize) 2#usize :=
  Array.make 2#usize [
    Array.make 7#usize [
      7419107434340287230#u64, 13516234469321282256#u64,
      4579026403410677479#u64, 10213206925286808080#u64,
      1811190989596264271#u64, 15886085123488077206#u64,
      7973141274055738437#u64
      ],
    Array.make 7#usize [
      7851483324496654630#u64, 16562802273350970620#u64,
      7933999503793022057#u64, 4192788803101208568#u64,
      6422700335835373008#u64, 6837577182618175337#u64, 8073531608288738281#u64
      ]
    ]

/-- [aggregate_verify::messages::hashed]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.hashed
  (pool : Slice api.message.Message) (short : Slice Std.Usize)
  (long : Slice Std.Usize) :
  Result (Option Bool)
  := do
  let x ← Array.index_usize messages.TIE_DIGESTS 0#usize
  let y ← Array.index_usize messages.TIE_DIGESTS 1#usize
  let p ← messages.picked_of pool short
  let p1 ← messages.picked_of pool long
  let p2 ← messages.picked_of pool short
  let p3 ← messages.picked_of pool long
  let s ← lift (Array.to_slice (Array.make 4#usize [ p, p1, p2, p3 ]))
  let s1 ← lift (Array.to_slice (Array.make 4#usize [ x, y, x, y ]))
  let o ← messages.gives s s1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let p4 ← messages.picked_of pool short
      let p5 ← messages.picked_of pool short
      let p6 ← messages.picked_of pool long
      let p7 ← messages.picked_of pool long
      let s2 ← lift (Array.to_slice (Array.make 4#usize [ p4, p5, p6, p7 ]))
      let s3 ← lift (Array.to_slice (Array.make 4#usize [ x, x, y, y ]))
      let o1 ← messages.gives s2 s3
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        if val1
        then
          let p8 ← messages.picked_of pool long
          let s4 ← lift (Array.to_slice (Array.make 1#usize [ p8 ]))
          let s5 ← lift (Array.to_slice (Array.make 1#usize [ y ]))
          messages.gives s4 s5
        else ok (some false)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Bool residual
    else ok (some false)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Bool residual

/-- [aggregate_verify::messages::tie_bytes]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.tie_bytes_loop.body
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Array Std.U8 340#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    340#usize)) (Array Std.U8 340#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes1)
  | some i =>
    let i1 ← i + 1#usize
    let i2 ← i / 256#usize
    let i3 ← i1 + i2
    let i4 ← lift (UScalar.cast .U8 i3)
    let a ← Array.update bytes1 i i4
    ok (cont (iter1, a))

/-- [aggregate_verify::messages::tie_bytes]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.tie_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Array Std.U8 340#usize) :
  Result (Array Std.U8 340#usize)
  := do
  loop
    (fun (iter1, bytes2) => messages.tie_bytes_loop.body iter1 bytes2)
    (iter, bytes1)

/-- [aggregate_verify::messages::tie_bytes]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.tie_bytes : Result (Array Std.U8 340#usize) := do
  let bytes1 := Array.repeat 340#usize 0#u8
  messages.tie_bytes_loop { start := 0#usize, «end» := 340#usize } bytes1

/-- [aggregate_verify::messages::TIE_VALUE_64]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.TIE_VALUE_64 : field.E 4#usize :=
  Array.make 4#usize [
    6410756267895828225#u64, 7672162840524501445#u64, 9853838882501213572#u64,
    12889465313030806290#u64
    ]

/-- [aggregate_verify::messages::TIE_VALUE]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.TIE_VALUE : field.E 4#usize :=
  Array.make 4#usize [
    8429451403965701923#u64, 4851517697672306959#u64, 8060157416766943474#u64,
    2612780185606236017#u64
    ]

/-- [aggregate_verify::messages::known_value]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.known_value
  (spare : Std.Usize) : Result (Option (field.E 4#usize)) := do
  if spare = 16#usize
  then ok (some messages.TIE_VALUE)
  else if spare = 64#usize
       then ok (some messages.TIE_VALUE_64)
       else ok none

/-- [aggregate_verify::messages::TIE_TAG]
    Source: 'aggregate/verify/src/messages.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.messages.TIE_TAG : Slice Std.U8 :=
  Array.to_slice
    (Array.make 23#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 109#u8, 101#u8, 115#u8, 115#u8, 97#u8, 103#u8, 101#u8, 45#u8,
      112#u8, 111#u8, 105#u8, 110#u8, 116#u8
      ])

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::start]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.start
  (self : messages.MessageList) (i : Std.Usize) :
  Result (Option Std.Usize)
  := do
  if i >= self.count
  then ok none
  else
    let i1 := alloc.vec.Vec.len self.starts
    if i < i1
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.starts i
      ok (some i2)
    else ok (some 0#usize)

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::picked]: loop body 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.messages.MessageList.picked_loop.body
  («from» : messages.MessageList) (places : Slice Std.Usize)
  (iter : core.slice.iter.Iter Std.Usize) (l : messages.MessageList) :
  Result (ControlFlow ((core.slice.iter.Iter Std.Usize) × messages.MessageList)
    (Option messages.MessageList))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => let ml ← messages.MessageList.ended l
            ok (done (some ml))
  | some i =>
    let o1 ← messages.MessageList.start «from» i
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (i1, _) ← messages.MessageList.run «from» val
      let i2 ← val + 1#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U64) «from».code { start := i2 }
      let i3 := Slice.len places
      let l1 ← messages.MessageList.push l i1 s i3
      ok (cont (iter1, l1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          messages.MessageList residual
      ok (done o2)

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::picked]: loop 0:
    Source: 'aggregate/verify/src/messages.rs' -/
@[rust_loop]
def _root_.aggregate_verify.messages.MessageList.picked_loop
  (iter : core.slice.iter.Iter Std.Usize) («from» : messages.MessageList)
  (places : Slice Std.Usize) (l : messages.MessageList) :
  Result (Option messages.MessageList)
  := do
  loop
    (fun (iter1, l1) => messages.MessageList.picked_loop.body «from» places
      iter1 l1)
    (iter, l)

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::picked]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.picked
  («from» : messages.MessageList) (places : Slice Std.Usize) :
  Result (Option messages.MessageList)
  := do
  let i := Slice.len places
  let l ← messages.MessageList.open i
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      places
  messages.MessageList.picked_loop iter «from» places l

/-- [aggregate_verify::messages::{impl core::cmp::PartialEq<aggregate_verify::messages::MessageList> for aggregate_verify::messages::MessageList}::eq]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.Insts.CoreCmpPartialEqMessageList.eq
  (self : messages.MessageList) (other : messages.MessageList) :
  Result Bool
  := do
  Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
    (core.cmp.PartialEqShared (core.cmp.PartialEqVec core.cmp.PartialEqU64))
    (self.count, self.code) (other.count, other.code)

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::message]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.message
  (self : messages.MessageList) (i : Std.Usize) :
  Result (Option api.message.Message)
  := do
  let o ← messages.MessageList.start self i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (len, body) ← messages.MessageList.run self val
    let m ← api.message.Message.again len body
    ok (some m)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      api.message.Message residual

/-- [aggregate_verify::messages::{aggregate_verify::messages::MessageList}::all_equal]:
    Source: 'aggregate/verify/src/messages.rs' -/
def _root_.aggregate_verify.messages.MessageList.all_equal
  (self : messages.MessageList) (m : api.message.Message) : Result Bool := do
  let o ← messages.MessageList.message self 0#usize
  match o with
  | none => ok false
  | some first =>
    let b ← alloc.vec.Vec.is_empty Global self.starts
    if b
    then api.message.Message.Insts.CoreCmpPartialEqMessage.eq first m
    else ok false

end aggregate_verify
