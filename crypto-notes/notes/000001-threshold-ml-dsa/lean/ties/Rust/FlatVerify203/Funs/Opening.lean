-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.AggregateHashSrcFrame
import Rust.FlatVerify203.Funs.Claims
import Rust.FlatVerify203.Funs.E
import Rust.FlatVerify203.Funs.Lib
import Rust.FlatVerify203.Funs.OpeningPlain
import Rust.FlatVerify203.Funs.OraclePlainKeyed
import Rust.FlatVerify203.Funs.Pins
import Rust.FlatVerify203.Funs.Rounds
import Rust.FlatVerify203.Funs.TranscriptWhole
import Rust.FlatVerify203.Funs.Tree
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::opening::columns]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.columns_loop.body
  (layout : pins.Layout) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← c % layout.word_blocks
    let i2 ← c / layout.word_blocks
    let i3 ← i2 <<< i
    let i4 ← i1 + i3
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::columns]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.columns_loop
  (layout : pins.Layout) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => opening.columns_loop.body layout i iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::columns]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.columns
  (layout : pins.Layout) (slots : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← 1#usize <<< layout.row_slot_bits
  let i1 ← core.num.Usize.div_ceil slots i
  let i2 ← layout.word_blocks * i1
  opening.columns_loop layout { start := 0#usize, «end» := i2 }
    layout.column_word_bits (alloc.vec.Vec.new Std.Usize)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Group}::weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.Group.weights_loop.body
  (all : alloc.vec.Vec e.E) (listed : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        listed i
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) all i1
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Group}::weights]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.Group.weights_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec e.E)
  (listed : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.Group.weights_loop.body all listed iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Group}::weights]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Group.weights
  (self : opening.Group) (layout : pins.Layout) (slots : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  let s := alloc.vec.Vec.deref self.column
  let all ← e.eq_table s
  let listed ← opening.columns layout slots
  let i := alloc.vec.Vec.len listed
  opening.Group.weights_loop { start := 0#usize, «end» := i } all listed
    (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Group}::commitment]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Group.commitment
  (self : opening.Group) (tree1 : Std.U8) (root : Array Std.U64 6#usize)
  (layout : pins.Layout) (slots : Std.Usize) (code : Array Std.Usize 2#usize) :
  Result opening.Commitment
  := do
  let weights1 ← opening.Group.weights self layout slots
  let size ← pins.Layout.log_rows layout
  let width := alloc.vec.Vec.len weights1
  let i ← Array.index_usize code 0#usize
  let i1 ← Array.index_usize code 1#usize
  ok
    {
      tree := tree1,
      root,
      size,
      log_inv_rate := i,
      queries := i1,
      width,
      weights := weights1
    }

/-- [aggregate_flat_verify_203::opening::weights_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.weights_at_loop.body
  (claims1 : Slice claims.Claim)
  (splits : Slice ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)))
  (row : Slice e.E) (column : Slice e.E) (bit : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (v, _) ← Slice.index_usize splits t
    let s := alloc.vec.Vec.deref v
    let e1 ← e.eq_eval s row
    let (_, v1) ← Slice.index_usize splits t
    let s1 := alloc.vec.Vec.deref v1
    let e2 ← e.eq_eval s1 column
    let place ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let c ← Slice.index_usize claims1 t
    let v2 ← claims.BitWeights.table c.bits
    let s2 := alloc.vec.Vec.deref v2
    let e3 ← e.plain.mle s2 bit
    let e4 ← e.E.Insts.CoreOpsArithMulEE.mul place e3
    let out1 ← alloc.vec.Vec.push out e4
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::weights_at]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.weights_at_loop
  (iter : core.ops.range.Range Std.Usize) (claims1 : Slice claims.Claim)
  (splits : Slice ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)))
  (row : Slice e.E) (column : Slice e.E) (bit : Slice e.E)
  (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.weights_at_loop.body claims1 splits row
      column bit iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::weights_at]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.weights_at
  (claims1 : Slice claims.Claim)
  (splits : Slice ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)))
  (row : Slice e.E) (column : Slice e.E) (bit : Slice e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  let i := Slice.len claims1
  opening.weights_at_loop { start := 0#usize, «end» := i } claims1 splits row
    column bit (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_203::opening::values]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.values_loop.body
  (claims1 : Slice claims.Claim) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let c ← Slice.index_usize claims1 t
    let out1 ← alloc.vec.Vec.push out c.value
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::values]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.values_loop
  (iter : core.ops.range.Range Std.Usize) (claims1 : Slice claims.Claim)
  (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.values_loop.body claims1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::values]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.values
  (claims1 : Slice claims.Claim) : Result (alloc.vec.Vec e.E) := do
  let i := Slice.len claims1
  opening.values_loop { start := 0#usize, «end» := i } claims1
    (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_203::opening::rising]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.rising_loop.body
  (u : e.E) (x : Slice e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let e1 ← e.E.Insts.CoreOpsArithMulEE.mul sum u
    let i := Slice.len x
    let i1 ← i - 1#usize
    let i2 ← i1 - j
    let e2 ← Slice.index_usize x i2
    let sum1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::opening::rising]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.rising_loop
  (iter : core.ops.range.Range Std.Usize) (u : e.E) (x : Slice e.E) (sum : e.E)
  :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => opening.rising_loop.body u x iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::opening::rising]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.rising (u : e.E) (x : Slice e.E) : Result e.E := do
  let i := Slice.len x
  opening.rising_loop { start := 0#usize, «end» := i } u x e.E.ZERO

/-- [aggregate_flat_verify_203::opening::bind_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.bind_at_loop.body
  (low : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (point : Slice e.E) (claim : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Slice e.E) × e.E) ((core.result.Result Unit
    Refusal) × transcript.whole.Reader × (Slice e.E) × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, point, claim))
  | some j =>
    let (r, tr1, claim1) ← rounds.plain tr claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← low + n
      let i1 ← i - 1#usize
      let i2 ← i1 - j
      let s ← Slice.update point i2 val
      ok (cont (iter1, tr1, s, claim1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, point, claim1))

/-- [aggregate_flat_verify_203::opening::bind_at]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.bind_at_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (point : Slice e.E) (low : Std.Usize) (n : Std.Usize) (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  loop
    (fun (iter1, tr1, point1, claim1) => opening.bind_at_loop.body low n iter1
      tr1 point1 claim1)
    (iter, tr, point, claim)

/-- [aggregate_flat_verify_203::opening::bind_at]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.opening.bind_at
  (tr : transcript.whole.Reader) (point : Slice e.E) (low : Std.Usize)
  (n : Std.Usize) (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  opening.bind_at_loop { start := 0#usize, «end» := n } tr point low n claim

/-- [aggregate_flat_verify_203::opening::bind]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.bind
  (tr : transcript.whole.Reader) (n : Std.Usize) (claim : e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  let point ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO n
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut point)
  let (r, tr1, s1, claim1) ← opening.bind_at tr s 0#usize n claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let point1 := deref_mut_back s1
    ok (core.result.Result.Ok point1, tr1, claim1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
    ok (r1, tr1, claim1)

/-- [aggregate_flat_verify_203::opening::aligned]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.aligned
  (tr : transcript.whole.Reader) (layout : pins.Layout)
  (claims1 : Slice claims.Claim)
  (splits : Slice ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) (u : e.E) :
  Result ((core.result.Result ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))
    Refusal) × transcript.whole.Reader)
  := do
  let v ← opening.values claims1
  let s := alloc.vec.Vec.deref v
  let h ← opening.rising u s
  let i ← pins.Layout.log_columns layout
  let top ← 6#usize + i
  let i1 ← pins.Layout.log_rows layout
  let i2 ← top + i1
  let (r, tr1, h1) ← opening.bind tr i2 h
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.read_list tr1 64#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let bit ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
          val { «end» := 6#usize }
      let column ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice e.E)
          val { start := 6#usize, «end» := top }
      let row ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          e.E) val { start := top }
      let v1 ← opening.weights_at claims1 splits row column bit
      let s1 := alloc.vec.Vec.deref v1
      let weight ← opening.rising u s1
      let s2 := alloc.vec.Vec.deref val1
      let e1 ← e.plain.mle s2 bit
      let e2 ← e.E.Insts.CoreOpsArithMulEE.mul weight e1
      let b ← e.E.Insts.CoreCmpPartialEqE.eq e2 h1
      let r2 ← need b check.Check.Alignment
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v2 ← joined e.E.Insts.CoreMarkerCopy row column
        ok (core.result.Result.Ok (v2, val1), tr2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)) (core.convert.FromSame
            Refusal) residual
        ok (r3, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)) (core.convert.FromSame
          Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)) (core.convert.FromSame
        Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::opening::single]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.single
  (tr : transcript.whole.Reader) (claim : claims.Claim)
  (split : ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) :
  Result ((core.result.Result ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))
    Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_list tr 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← claims.BitWeights.table claim.bits
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref val
    let e1 ← e.plain.dot s s1
    let b ← e.E.Insts.CoreCmpPartialEqE.eq e1 claim.value
    let r1 ← need b check.Check.RingSwitch
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (v1, v2) := split
      let s2 := alloc.vec.Vec.deref v1
      let s3 := alloc.vec.Vec.deref v2
      let v3 ← joined e.E.Insts.CoreMarkerCopy s2 s3
      ok (core.result.Result.Ok (v3, val), tr1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)) (core.convert.FromSame
          Refusal) residual
      ok (r2, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)) (core.convert.FromSame
        Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::opening::splits]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.splits_loop.body
  (layout : pins.Layout) (claims1 : Slice claims.Claim)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)))) (core.result.Result
    (alloc.vec.Vec ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) Refusal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some t =>
    let c ← Slice.index_usize claims1 t
    let o1 ← claims.Claim.split c layout
    match o1 with
    | none => ok (done (core.result.Result.Err check.Check.ClaimShape))
    | some split =>
      let out1 ← alloc.vec.Vec.push out split
      ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::splits]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.splits_loop
  (iter : core.ops.range.Range Std.Usize) (layout : pins.Layout)
  (claims1 : Slice claims.Claim)
  (out : alloc.vec.Vec ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) :
  Result (core.result.Result (alloc.vec.Vec ((alloc.vec.Vec e.E) ×
    (alloc.vec.Vec e.E))) Refusal)
  := do
  loop
    (fun (iter1, out1) => opening.splits_loop.body layout claims1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::splits]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.splits
  (layout : pins.Layout) (claims1 : Slice claims.Claim) :
  Result (core.result.Result (alloc.vec.Vec ((alloc.vec.Vec e.E) ×
    (alloc.vec.Vec e.E))) Refusal)
  := do
  let i := Slice.len claims1
  opening.splits_loop { start := 0#usize, «end» := i } layout claims1
    (alloc.vec.Vec.new ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)))

/-- [aggregate_flat_verify_203::opening::slices]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.slices
  (tr : transcript.whole.Reader) (layout : pins.Layout)
  (claims1 : Slice claims.Claim) :
  Result ((core.result.Result ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))
    Refusal) × transcript.whole.Reader)
  := do
  let r ← opening.splits layout claims1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (u, tr1) ← transcript.whole.Reader.draw_e tr
    let i := Slice.len claims1
    if i = 1#usize
    then
      let c ← Slice.index_usize claims1 0#usize
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) val 0#usize
      opening.single tr1 c p
    else
      let s := alloc.vec.Vec.deref val
      opening.aligned tr1 layout claims1 s u
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)) (core.convert.FromSame
        Refusal) residual
    ok (r1, tr)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Group}::read]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Group.read
  (tr : transcript.whole.Reader) (layout : pins.Layout)
  (claims1 : Slice claims.Claim) :
  Result ((core.result.Result opening.Group Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← opening.slices tr layout claims1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (rho, slices) := val
    let (first, tr2) ← transcript.whole.Reader.draw_e tr1
    let (e1, tr3) ← transcript.whole.Reader.draw_e tr2
    let s := alloc.vec.Vec.deref slices
    let claim ← opening.plain.switch_claim (Array.make 2#usize [ first, e1 ]) s
    let i ← pins.Layout.log_columns layout
    let (r1, tr4, claim1) ← opening.bind tr3 i claim
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok
        {
          rho,
          column := val1,
          switch := (Array.make 2#usize [ first, e1 ]),
          claim := claim1
        }, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          opening.Group (core.convert.FromSame Refusal) residual
      ok (r2, tr4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        opening.Group (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::opening::slot_oracle]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.slot_oracle
  (tr : transcript.whole.Reader) (pin : pins.Pin) (slots : Std.Usize)
  (root : Array Std.U64 6#usize) (claims1 : Slice claims.Claim) :
  Result ((core.result.Result (opening.Group × opening.Commitment) Refusal) ×
    transcript.whole.Reader)
  := do
  let (pin1, b) ←
    if slots >= 1#usize
    then do
         let i ← 1#usize <<< pin.n
         ok (pin, decide (slots <= i))
    else ok (pin, false)
  let r ← need b check.Check.ClassShape
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let layout ← pins.Pin.layout pin1
    let (r1, tr1) ← opening.Group.read tr layout claims1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let c1 ←
        opening.Group.commitment val aggregate_hash.frame.C1 root layout slots
          (Array.make 2#usize [
            pin1.opening.log_inv_rate, pin1.opening.queries
            ])
      ok (core.result.Result.Ok (val, c1), tr1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (opening.Group × opening.Commitment) (core.convert.FromSame Refusal)
          residual
      ok (r2, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (opening.Group × opening.Commitment) (core.convert.FromSame Refusal)
        residual
    ok (r1, tr)

/-- [aggregate_flat_verify_203::opening::none_zero]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.none_zero_loop.body
  (point : Slice e.E) (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let e1 ← Slice.index_usize point i
    let b ←
      core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE e1
        e.E.ZERO
    ok (cont (iter1, all && b))

/-- [aggregate_flat_verify_203::opening::none_zero]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.none_zero_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice e.E) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => opening.none_zero_loop.body point iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::opening::none_zero]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.none_zero (point : Slice e.E) : Result Bool := do
  let i := Slice.len point
  opening.none_zero_loop { start := 0#usize, «end» := i } point true

/-- [aggregate_flat_verify_203::opening::weight_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.weight_of_loop.body
  (jobs : Slice (Bool × e.E)) (iter : core.ops.range.Range Std.Usize)
  (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (_, e1) ← Slice.index_usize jobs i
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::opening::weight_of]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.weight_of_loop
  (iter : core.ops.range.Range Std.Usize) (jobs : Slice (Bool × e.E))
  (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => opening.weight_of_loop.body jobs iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::opening::weight_of]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.weight_of (jobs : Slice (Bool × e.E)) : Result e.E := do
  let i := Slice.len jobs
  opening.weight_of_loop { start := 0#usize, «end» := i } jobs e.E.ZERO

/-- [aggregate_flat_verify_203::opening::all_open]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.all_open_loop.body
  (jobs : Slice (Bool × e.E)) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i => let (b, _) ← Slice.index_usize jobs i
              ok (cont (iter1, all && b))

/-- [aggregate_flat_verify_203::opening::all_open]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.all_open_loop
  (iter : core.ops.range.Range Std.Usize) (jobs : Slice (Bool × e.E))
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => opening.all_open_loop.body jobs iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::opening::all_open]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.all_open (jobs : Slice (Bool × e.E)) : Result Bool := do
  let i := Slice.len jobs
  opening.all_open_loop { start := 0#usize, «end» := i } jobs true

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Outside}::weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.Outside.weight_loop.body
  (i : Std.Usize) (point : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (product : e.E) (z : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some j =>
    let i1 ← i - 1#usize
    let i2 ← i1 - j
    let p ← Slice.index_usize point i2
    let e1 ← e.E.plus_one p
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul p z
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    let product1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign product e3
    let z1 ← e.E.sq z
    ok (cont (iter1, product1, z1))

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Outside}::weight]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.Outside.weight_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (point : Slice e.E)
  (product : e.E) (z : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, product1, z1) => opening.Outside.weight_loop.body i point
      iter1 product1 z1)
    (iter, product, z)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Outside}::weight]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.opening.Outside.weight
  (self : opening.Outside) (point : Slice e.E) : Result e.E := do
  opening.Outside.weight_loop { start := 0#usize, «end» := self.size }
    self.size point self.gamma self.z

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::outside_weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.Opened.outside_weight_loop.body
  (v : alloc.vec.Vec e.E) (v1 : alloc.vec.Vec opening.Outside)
  (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        opening.Outside) v1 i
    let s := alloc.vec.Vec.deref v
    let e1 ← opening.Outside.weight o1 s
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::outside_weight]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.Opened.outside_weight_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec e.E)
  (v1 : alloc.vec.Vec opening.Outside) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => opening.Opened.outside_weight_loop.body v v1 iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::outside_weight]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.outside_weight (self : opening.Opened) : Result e.E := do
  let i := alloc.vec.Vec.len self.outside
  opening.Opened.outside_weight_loop { start := 0#usize, «end» := i }
    self.point self.outside e.E.ZERO

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Commitment}::depth]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Commitment.depth
  (self : opening.Commitment) : Result Std.Usize := do
  self.size + self.log_inv_rate

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::opens]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Set.opens
  (self : opening.Set) (start : oracle.plain.keyed.Start) : Result Bool := do
  let i ← opening.Commitment.depth self.to
  let s := alloc.vec.Vec.deref self.distinct
  let s1 := alloc.vec.Vec.deref self.rows
  let s2 := alloc.vec.Vec.deref self.siblings
  let o ← tree.root start self.to.tree i s s1 self.to.width s2
  match o with
  | none => ok false
  | some root =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 root
      self.to.root

/-- [aggregate_flat_verify_203::opening::falling]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.falling_loop.body
  (u : e.E) (x : Slice e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let e1 ← e.E.Insts.CoreOpsArithMulEE.mul sum u
    let e2 ← Slice.index_usize x t
    let sum1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::opening::falling]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.falling_loop
  (iter : core.ops.range.Range Std.Usize) (u : e.E) (x : Slice e.E) (sum : e.E)
  :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => opening.falling_loop.body u x iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::opening::falling]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.falling (u : e.E) (x : Slice e.E) : Result e.E := do
  let i := Slice.len x
  opening.falling_loop { start := 0#usize, «end» := i } u x e.E.ZERO

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::weight]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Set.weight
  (self : opening.Set) (point : Slice e.E) : Result e.E := do
  let s := alloc.vec.Vec.deref self.queries
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) point { «end» := self.to.size }
  let v ← opening.plain.row_weights s s1
  let s2 := alloc.vec.Vec.deref v
  let e1 ← opening.falling self.gamma s2
  e.E.Insts.CoreOpsArithMulEE.mul e1 self.last_power

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Group}::weight]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Group.weight
  (self : opening.Group) (point : Slice e.E) : Result e.E := do
  let i := alloc.vec.Vec.len self.rho
  let i1 := alloc.vec.Vec.len self.column
  let i2 ← i - i1
  let rows ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) point { «end» := i2 }
  let s := alloc.vec.Vec.deref self.rho
  let s1 := alloc.vec.Vec.deref self.column
  let v ← joined e.E.Insts.CoreMarkerCopy rows s1
  let s2 := alloc.vec.Vec.deref v
  opening.plain.switch_weight self.switch s s2

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::job]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.job
  (self : opening.Opened) (start : oracle.plain.keyed.Start)
  (groups : Slice opening.Group) (factors : Array e.E 3#usize) (i : Std.Usize)
  :
  Result (Bool × e.E)
  := do
  let i1 := alloc.vec.Vec.len self.sets
  if i < i1
  then
    let i2 := Slice.len groups
    let factor ← if i < i2
                 then Array.index_usize factors i
                 else e.E.ONE
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opening.Set)
        self.sets i
    let b ← opening.Set.opens s start
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opening.Set)
        self.sets i
    let s2 := alloc.vec.Vec.deref self.point
    let e1 ← opening.Set.weight s1 s2
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul factor e1
    ok (b, e2)
  else
    let i2 := alloc.vec.Vec.len self.sets
    let g ← i - i2
    let i3 ← 2#usize * g
    let e1 ← Array.index_usize factors i3
    let g1 ← Slice.index_usize groups g
    let s := alloc.vec.Vec.deref self.point
    let e2 ← opening.Group.weight g1 s
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    ok (true, e3)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::close]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.Opened.close_loop.body
  (e1 : e.E) (i : Std.Usize) (v : alloc.vec.Vec e.E)
  (v1 : alloc.vec.Vec opening.Set) (v2 : alloc.vec.Vec opening.Outside)
  (start : oracle.plain.keyed.Start) (groups : Slice opening.Group)
  (factors : Array e.E 3#usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Bool × e.E)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Bool
    × e.E))) (alloc.vec.Vec (Bool × e.E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i1 =>
    let p ←
      opening.Opened.job
        { claim := e1, size := i, point := v, sets := v1, outside := v2 } start
        groups factors i1
    let all1 ← alloc.vec.Vec.push all p
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::close]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.Opened.close_loop
  (iter : core.ops.range.Range Std.Usize) (e1 : e.E) (i : Std.Usize)
  (v : alloc.vec.Vec e.E) (v1 : alloc.vec.Vec opening.Set)
  (v2 : alloc.vec.Vec opening.Outside) (start : oracle.plain.keyed.Start)
  (groups : Slice opening.Group) (factors : Array e.E 3#usize)
  (all : alloc.vec.Vec (Bool × e.E)) :
  Result (alloc.vec.Vec (Bool × e.E))
  := do
  loop
    (fun (iter1, all1) => opening.Opened.close_loop.body e1 i v v1 v2 start
      groups factors iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::close]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.close
  {T0 : Type} (runRunnerInst : run.Runner T0) (self : opening.Opened)
  (start : oracle.plain.keyed.Start) (groups : Slice opening.Group)
  (factors : Array e.E 3#usize) (last : Slice e.E) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let i := alloc.vec.Vec.len self.sets
  let i1 := Slice.len groups
  let count ← i + i1
  let jobs ←
    opening.Opened.close_loop { start := 0#usize, «end» := count } self.claim
      self.size self.point self.sets self.outside start groups factors
      (alloc.vec.Vec.new (Bool × e.E))
  let i2 := alloc.vec.Vec.len jobs
  let b : Bool ←
    if i2 = count
    then let s := alloc.vec.Vec.deref jobs
         opening.all_open s
    else ok false
  let r ← need b check.Check.Root
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref jobs
    let e1 ← opening.weight_of s
    let e2 ← opening.Opened.outside_weight self
    let weight ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
        self.point { «end» := self.size }
    let «at» ← e.plain.mle last s1
    let e3 ← Array.index_usize factors 0#usize
    let b1 ←
      core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE e3
        e.E.ZERO
    let r1 ← need b1 check.Check.BlockChallenge
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref self.point
      let b2 ← opening.none_zero s2
      let b3 : Bool ←
        if b2
        then
          do
          let b4 ←
            core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE
              «at» e.E.ZERO
          if b4
          then
            let e4 ← e.E.Insts.CoreOpsArithMulEE.mul weight «at»
            e.E.Insts.CoreCmpPartialEqE.eq e4 self.claim
          else ok false
        else ok false
      need b3 check.Check.LastEvaluation
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_203::opening::place]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.place_loop.body
  (rising : Slice Std.U32) (x : Std.U32) (j : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len rising
  if j < i
  then
    let i1 ← Slice.index_usize rising j
    if i1 < x
    then let j1 ← j + 1#usize
         ok (cont j1)
    else ok (done j)
  else ok (done j)

/-- [aggregate_flat_verify_203::opening::place]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.place_loop
  (rising : Slice Std.U32) (x : Std.U32) (j : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun j1 => opening.place_loop.body rising x j1)
    j

/-- [aggregate_flat_verify_203::opening::place]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.opening.place
  (rising : Slice Std.U32) (x : Std.U32) : Result Std.Usize := do
  opening.place_loop rising x 0#usize

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::picked]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.Set.picked_loop.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32) (folded : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let s := alloc.vec.Vec.deref v1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v q
    let i1 ← opening.place s i
    let e1 ← Slice.index_usize folded i1
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::picked]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.Set.picked_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (folded : Slice e.E) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.Set.picked_loop.body v v1 folded iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::picked]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Set.picked
  (self : opening.Set) (folded : Slice e.E) : Result (alloc.vec.Vec e.E) := do
  let i := alloc.vec.Vec.len self.queries
  opening.Set.picked_loop { start := 0#usize, «end» := i } self.queries
    self.distinct folded (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_203::opening::element]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.element_loop.body
  (words1 : Slice Std.U64) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some l =>
    let i ← «at» + l
    let i1 ← Slice.index_usize words1 i
    let a ← Array.update limbs l i1
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_203::opening::element]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.element_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  («at» : Std.Usize) (limbs : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, limbs1) => opening.element_loop.body words1 «at» iter1 limbs1)
    (iter, limbs)

/-- [aggregate_flat_verify_203::opening::element]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.element
  (words1 : Slice Std.U64) («at» : Std.Usize) : Result e.E := do
  let limbs := Array.repeat 4#usize 0#u64
  let limbs1 ←
    opening.element_loop { start := 0#usize, «end» := e.E.WORDS } words1 «at»
      limbs
  ok limbs1

/-- [aggregate_flat_verify_203::opening::elements]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.elements_loop.body
  (words1 : Slice Std.U64) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← e.E.WORDS * j
    let i1 ← «at» + i
    let e1 ← opening.element words1 i1
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::elements]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.elements_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  («at» : Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.elements_loop.body words1 «at» iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::elements]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.opening.elements
  (words1 : Slice Std.U64) («at» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  opening.elements_loop { start := 0#usize, «end» := n } words1 «at»
    (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_203::opening::fold_elements]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.fold_elements_loop.body
  (rows : Slice Std.U64) (weights1 : Slice e.E) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← e.E.WORDS * n
    let i2 ← i1 * i
    let v ← opening.elements rows i2 n
    let s := alloc.vec.Vec.deref v
    let e1 ← e.plain.dot s weights1
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::fold_elements]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.fold_elements_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64)
  (weights1 : Slice e.E) (n : Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.fold_elements_loop.body rows weights1 n iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::fold_elements]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.fold_elements
  (rows : Slice Std.U64) (count : Std.Usize) (weights1 : Slice e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  let n := Slice.len weights1
  opening.fold_elements_loop { start := 0#usize, «end» := count } rows weights1
    n (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::value]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Set.value (self : opening.Set) : Result e.E := do
  let folded ←
    if self.to.tree < aggregate_hash.frame.LEVEL_0
    then
      let s := alloc.vec.Vec.deref self.rows
      let i := alloc.vec.Vec.len self.distinct
      let s1 := alloc.vec.Vec.deref self.to.weights
      opening.plain.fold_words s i s1
    else
      let s := alloc.vec.Vec.deref self.rows
      let i := alloc.vec.Vec.len self.distinct
      let s1 := alloc.vec.Vec.deref self.to.weights
      opening.fold_elements s i s1
  let s := alloc.vec.Vec.deref folded
  let v ← opening.Set.picked self s
  let s1 := alloc.vec.Vec.deref v
  let e1 ← opening.falling self.gamma s1
  e.E.Insts.CoreOpsArithMulEE.mul e1 self.last_power

/-- [aggregate_flat_verify_203::opening::least_from]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.least_from_loop.body
  (positions : Slice Std.U32) (floor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done least)
  | some i =>
    let i1 ← Slice.index_usize positions i
    let x ← lift (UScalar.cast .U64 i1)
    if floor <= x
    then if x < least
         then ok (cont (iter1, x))
         else ok (cont (iter1, least))
    else ok (cont (iter1, least))

/-- [aggregate_flat_verify_203::opening::least_from]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.least_from_loop
  (iter : core.ops.range.Range Std.Usize) (positions : Slice Std.U32)
  (floor : Std.U64) (least : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, least1) => opening.least_from_loop.body positions floor iter1
      least1)
    (iter, least)

/-- [aggregate_flat_verify_203::opening::least_from]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.least_from
  (positions : Slice Std.U32) (floor : Std.U64) : Result Std.U64 := do
  let least ← 1#u64 <<< 32#i32
  let i := Slice.len positions
  opening.least_from_loop { start := 0#usize, «end» := i } positions floor
    least

/-- [aggregate_flat_verify_203::opening::distinct]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.distinct_loop.body
  (positions : Slice Std.U32) (out : alloc.vec.Vec Std.U32) (next : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × Std.U64) (alloc.vec.Vec
    Std.U32))
  := do
  let i ← 1#u64 <<< 32#i32
  if next < i
  then
    let i1 ← lift (UScalar.cast .U32 next)
    let out1 ← alloc.vec.Vec.push out i1
    let i2 ← next + 1#u64
    let next1 ← opening.least_from positions i2
    ok (cont (out1, next1))
  else ok (done out)

/-- [aggregate_flat_verify_203::opening::distinct]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.distinct_loop
  (positions : Slice Std.U32) (out : alloc.vec.Vec Std.U32) (next : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (out1, next1) => opening.distinct_loop.body positions out1 next1)
    (out, next)

/-- [aggregate_flat_verify_203::opening::distinct]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.distinct
  (positions : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let next ← opening.least_from positions 0#u64
  opening.distinct_loop positions (alloc.vec.Vec.new Std.U32) next

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Set}::read]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Set.read
  (tr : transcript.whole.Reader) («to» : opening.Commitment)
  (queries : alloc.vec.Vec Std.U32) (gamma : e.E) (last_power : e.E) :
  Result ((core.result.Result opening.Set Refusal) × transcript.whole.Reader)
  := do
  let s := alloc.vec.Vec.deref queries
  let distinct ← opening.distinct s
  let i := alloc.vec.Vec.len distinct
  let i1 ← i * «to».width
  let (r, tr1) ← transcript.whole.Reader.hints tr i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let rows ← alloc.slice.Slice.to_vec core.clone.CloneU64 val
    let i2 ← opening.Commitment.depth «to»
    let s1 := alloc.vec.Vec.deref distinct
    let i3 ← tree.siblings i2 s1
    let i4 ← i3 * transcript.whole.DIGEST
    let (r1, tr2) ← transcript.whole.Reader.hints tr1 i4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let siblings ← alloc.slice.Slice.to_vec core.clone.CloneU64 val1
      ok (core.result.Result.Ok
        { «to», queries, distinct, rows, siblings, gamma, last_power }, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          opening.Set (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        opening.Set (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::opening::positions_from]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.positions_from_loop.body
  (words1 : Slice Std.U64) (depth : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let i := Slice.len words1
    let half ←
      if q < i
      then Slice.index_usize words1 q
      else
        do
        let i1 := Slice.len words1
        let i2 ← q - i1
        let i3 ← Slice.index_usize words1 i2
        i3 >>> 32#i32
    let i1 ← 1#u64 <<< depth
    let i2 ← half % i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::opening::positions_from]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.positions_from_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (depth : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.positions_from_loop.body words1 depth iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify_203::opening::positions_from]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.positions_from
  (words1 : Slice Std.U64) (first : Std.Usize) (queries : Std.Usize)
  (depth : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← first + queries
  opening.positions_from_loop { start := first, «end» := i } words1 depth
    (alloc.vec.Vec.new Std.U32)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::add]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.add
  (self : opening.Opened) (tr : transcript.whole.Reader)
  («to» : opening.Commitment) (words1 : Slice Std.U64) (first : Std.Usize)
  (powers : Array e.E 2#usize) :
  Result ((core.result.Result Unit Refusal) × opening.Opened ×
    transcript.whole.Reader)
  := do
  let i ← opening.Commitment.depth «to»
  let queries ← opening.positions_from words1 first «to».queries i
  let e1 ← Array.index_usize powers 0#usize
  let e2 ← Array.index_usize powers 1#usize
  let (r, tr1) ← opening.Set.read tr «to» queries e1 e2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let e3 ← opening.Set.value val
    let e4 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign self.claim e3
    let v ← alloc.vec.Vec.push self.sets val
    ok (core.result.Result.Ok (), { self with claim := e4, sets := v }, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
    ok (r1, self, tr1)

/-- [aggregate_flat_verify_203::opening::drawn_words]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.drawn_words_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (alloc.vec.Vec Std.U64))
    (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tr.chain, tr.rest, out))
  | some _ =>
    let (i, tr1) ← transcript.whole.Reader.draw tr
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, tr1, out1))

/-- [aggregate_flat_verify_203::opening::drawn_words]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.drawn_words_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (out : alloc.vec.Vec Std.U64) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, tr1, out1) => opening.drawn_words_loop.body iter1 tr1 out1)
    (iter, tr, out)

/-- [aggregate_flat_verify_203::opening::drawn_words]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.drawn_words
  (tr : transcript.whole.Reader) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × transcript.whole.Reader)
  := do
  let (c, s, out) ←
    opening.drawn_words_loop { start := 0#usize, «end» := n } tr
      (alloc.vec.Vec.new Std.U64)
  ok (out, { chain := c, rest := s })

/-- [aggregate_flat_verify_203::opening::index_words]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.index_words (queries : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil queries 2#usize

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::query]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.query
  (self : opening.Opened) (tr : transcript.whole.Reader) (bits : Std.U32)
  (first : opening.Commitment) (second : Option opening.Commitment) :
  Result ((core.result.Result e.E Refusal) × opening.Opened ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.grind tr bits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (second1, more) ←
      match second with
      | none => ok (none, 0#usize)
      | some c => ok (second, c.queries)
    let i ← first.queries + more
    let i1 ← opening.index_words i
    let (words1, tr2) ← opening.drawn_words tr1 i1
    let (gamma, tr3) ← transcript.whole.Reader.draw_e tr2
    let square ← e.E.sq gamma
    let s := alloc.vec.Vec.deref words1
    let i2 ← lift (UScalar.cast .U64 more)
    let e1 ← e.E.pow gamma i2
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul square e1
    let (r1, self1, tr4) ←
      opening.Opened.add self tr3 first s 0#usize
        (Array.make 2#usize [ gamma, e2 ])
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match second1 with
      | none => ok (core.result.Result.Ok gamma, self1, tr4)
      | some c =>
        let s1 := alloc.vec.Vec.deref words1
        let (r2, self2, tr5) ←
          opening.Opened.add self1 tr4 c s1 first.queries
            (Array.make 2#usize [ gamma, square ])
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok gamma, self2, tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              e.E (core.convert.FromSame Refusal) residual
          ok (r3, self2, tr5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          e.E (core.convert.FromSame Refusal) residual
      ok (r2, self1, tr4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, self, tr1)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::last]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.last
  (self : opening.Opened) (tr : transcript.whole.Reader) (s : pins.Schedule)
  (next : opening.Commitment) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) × opening.Opened ×
    transcript.whole.Reader)
  := do
  let i ← 1#usize <<< self.size
  let (r, tr1) ← transcript.whole.Reader.read_list tr i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← Array.index_usize s.grinding.items s.levels.len
    let (r1, self1, tr2) ← opening.Opened.query self tr1 i1 next none
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self1.point)
      let (r2, tr3, s2, e1) ←
        opening.bind_at tr2 s1 0#usize self1.size self1.claim
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v := deref_mut_back s2
        ok (core.result.Result.Ok val, { self1 with claim := e1, point := v },
          tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
        let v := deref_mut_back s2
        ok (r3, { self1 with claim := e1, point := v }, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
      ok (r2, self1, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
    ok (r1, self, tr1)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::level]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.level
  (self : opening.Opened) (tr : transcript.whole.Reader)
  (t : (Std.Usize × pins.Level × Std.U32)) (first : opening.Commitment)
  (second : Option opening.Commitment) (listed : Std.Usize) :
  Result ((core.result.Result opening.Commitment Refusal) × opening.Opened ×
    transcript.whole.Reader)
  := do
  let (l, v, bits) := t
  let (r, tr1) ← transcript.whole.Reader.read_root tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (z, tr2) ← transcript.whole.Reader.draw_e tr1
    let (r1, tr3) ← transcript.whole.Reader.read_e tr2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, self1, tr4) ← opening.Opened.query self tr3 bits first second
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let e1 ← e.E.Insts.CoreOpsArithMulEE.mul val2 val1
        let e2 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign self1.claim e1
        let v1 ←
          alloc.vec.Vec.push self1.outside
            ({ gamma := val2, z, size := self1.size } : opening.Outside)
        let size ← self1.size - v.fold
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self1.point)
        let (r3, tr5, s1, e3) ← opening.bind_at tr4 s size v.fold e2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v2 := deref_mut_back s1
          let i ← size + v.fold
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              e.E) v2 { start := size, «end» := i }
          let weights1 ← e.eq_table s2
          let weights2 ← alloc.vec.Vec.truncate Global weights1 listed
          let i1 ← lift (UScalar.cast .U8 l)
          let tree1 ← aggregate_hash.frame.LEVEL_0 + i1
          let i2 := alloc.vec.Vec.len weights2
          let width ← e.E.WORDS * i2
          ok (core.result.Result.Ok
            {
              tree := tree1,
              root := val,
              size,
              log_inv_rate := v.log_inv_rate,
              queries := v.queries,
              width,
              weights := weights2
            }, { self1 with claim := e3, size, point := v2, outside := v1 },
            tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              opening.Commitment (core.convert.FromSame Refusal) residual
          let v2 := deref_mut_back s1
          ok (r4, { self1 with claim := e3, size, point := v2, outside := v1 },
            tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            opening.Commitment (core.convert.FromSame Refusal) residual
        ok (r3, self1, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          opening.Commitment (core.convert.FromSame Refusal) residual
      ok (r2, self, tr3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        opening.Commitment (core.convert.FromSame Refusal) residual
    ok (r1, self, tr1)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::levels]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.Opened.levels_loop.body
  (a : Array pins.Level 3#usize) (f : pins.Few Std.U32 4#usize)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Opened)
  (tr : transcript.whole.Reader) (next : opening.Commitment) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Opened ×
    transcript.whole.Reader × opening.Commitment) ((core.result.Result
    opening.Commitment Refusal) × opening.Opened × transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok next, self, tr))
  | some l =>
    let v ← Array.index_usize a l
    let i ← Array.index_usize f.items l
    let i1 ← 1#usize <<< v.fold
    let (r, self1, tr1) ← opening.Opened.level self tr (l, v, i) next none i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, self1, tr1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          opening.Commitment (core.convert.FromSame Refusal) residual
      ok (done (r1, self1, tr1))

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::levels]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.Opened.levels_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Opened)
  (tr : transcript.whole.Reader) (a : Array pins.Level 3#usize)
  (f : pins.Few Std.U32 4#usize) (next : opening.Commitment) :
  Result ((core.result.Result opening.Commitment Refusal) × opening.Opened ×
    transcript.whole.Reader)
  := do
  loop
    (fun (iter1, self1, tr1, next1) => opening.Opened.levels_loop.body a f
      iter1 self1 tr1 next1)
    (iter, self, tr, next)

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::levels]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.opening.Opened.levels
  (self : opening.Opened) (tr : transcript.whole.Reader) (s : pins.Schedule)
  («from» : Std.Usize) (next : opening.Commitment) :
  Result ((core.result.Result opening.Commitment Refusal) × opening.Opened ×
    transcript.whole.Reader)
  := do
  opening.Opened.levels_loop { start := «from», «end» := s.levels.len } self tr
    s.levels.items s.grinding next

/-- [aggregate_flat_verify_203::opening::{aggregate_flat_verify_203::opening::Opened}::new]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.Opened.new
  (claim : e.E) (size : Std.Usize) : Result opening.Opened := do
  let v ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO size
  ok
    {
      claim,
      size,
      point := v,
      sets := (alloc.vec.Vec.new opening.Set),
      outside := (alloc.vec.Vec.new opening.Outside)
    }

/-- [aggregate_flat_verify_203::opening::verify]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.verify
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (pin : pins.Pin) (slots : Std.Usize) (root : Array Std.U64 6#usize)
  (claims1 : Slice claims.Claim) (run1 : T0) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader)
  := do
  let b ← pins.Form.Insts.CoreCmpPartialEqForm.eq pin.form pins.Form.Whole
  let expected ← if b
                 then ok 1#usize
                 else ok 2#usize
  let i := Slice.len claims1
  let r ← need (i = expected) check.Check.ClassShape
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let start ← transcript.whole.Reader.tree_start tr
    let (r1, tr1) ← opening.slot_oracle tr pin slots root claims1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (group, c1) := val
      let opened ← opening.Opened.new group.claim c1.size
      let (r2, opened1, tr2) ←
        opening.Opened.levels opened tr1 pin.opening 0#usize c1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r3, opened2, tr3) ←
          opening.Opened.last opened1 tr2 pin.opening val1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let e1 ← e.E.ONE
          let a := Array.repeat 3#usize e1
          let s ← lift (Array.to_slice (Array.make 1#usize [ group ]))
          let s1 := alloc.vec.Vec.deref val2
          let r4 ← opening.Opened.close runRunnerInst opened2 start s a s1 run1
          ok (r4, tr3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Refusal) residual
          ok (r4, tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
        ok (r3, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (r2, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
    ok (r1, tr)

/-- [aggregate_flat_verify_203::opening::blocks]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.opening.blocks_loop.body
  (point : Slice e.E) (iter : core.ops.range.Range Std.Usize) (second : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done second)
  | some b =>
    let e1 ← Slice.index_usize point b
    let e2 ← e.E.plus_one e1
    let second1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign second e2
    ok (cont (iter1, second1))

/-- [aggregate_flat_verify_203::opening::blocks]: loop 0:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.opening.blocks_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice e.E) (second : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, second1) => opening.blocks_loop.body point iter1 second1)
    (iter, second)

/-- [aggregate_flat_verify_203::opening::blocks]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.blocks
  (point : Slice e.E) (c1_size : Std.Usize) (c2_size : Std.Usize) :
  Result (Array e.E 2#usize)
  := do
  let second ← Slice.index_usize point c1_size
  let second1 ←
    opening.blocks_loop { start := c2_size, «end» := c1_size } point second
  let e1 ← Slice.index_usize point c1_size
  let e2 ← e.E.plus_one e1
  ok (Array.make 2#usize [ e2, second1 ])

/-- [aggregate_flat_verify_203::opening::verify_joined]:
    Source: 'aggregate/flat-verify/src/opening.rs' -/
def _root_.aggregate_flat_verify_203.opening.verify_joined
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (pin : pins.registered.RegisteredPin) (slots : Std.Usize)
  (roots : Array (Array Std.U64 6#usize) 2#usize) (first : Slice claims.Claim)
  (second : Slice claims.Claim) (run1 : T0) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader)
  := do
  let start ← transcript.whole.Reader.tree_start tr
  let a ← Array.index_usize roots 0#usize
  let (r, tr1) ← opening.slot_oracle tr pin.base slots a first
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (group, c1) := val
    let layout ← pins.registered.RegisteredPin.fold_layout pin
    let (r1, tr2) ← opening.Group.read tr1 layout second
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a1 ← Array.index_usize roots 1#usize
      let i ← 1#usize <<< layout.slot_bits
      let c2 ←
        opening.Group.commitment val1 aggregate_hash.frame.C2 a1 layout i
          (Array.make 2#usize [ pin.folds.log_inv_rate, pin.folds.queries ])
      let (join, tr3) ← transcript.whole.Reader.draw_e tr2
      let e1 ← e.E.Insts.CoreOpsArithMulEE.mul join val1.claim
      let e2 ← e.E.Insts.CoreOpsArithAddEE.add group.claim e1
      let i1 ← c1.size + 1#usize
      let opened ← opening.Opened.new e2 i1
      let l ← Array.index_usize pin.base.opening.levels.items 0#usize
      let i2 ← Array.index_usize pin.base.opening.grinding.items 0#usize
      let listed ← pins.registered.RegisteredPin.first_level_elements pin
      let (r2, opened1, tr4) ←
        opening.Opened.level opened tr3 (0#usize, l, i2) c1 (some c2) listed
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, opened2, tr5) ←
          opening.Opened.levels opened1 tr4 pin.base.opening 1#usize val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, opened3, tr6) ←
            opening.Opened.last opened2 tr5 pin.base.opening val3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let s := alloc.vec.Vec.deref opened3.point
            let a2 ← opening.blocks s c1.size c2.size
            let b1 ← Array.index_usize a2 0#usize
            let b2 ← Array.index_usize a2 1#usize
            let s1 ← lift (Array.to_slice (Array.make 2#usize [ group, val1 ]))
            let e3 ← e.E.Insts.CoreOpsArithMulEE.mul b2 join
            let s2 := alloc.vec.Vec.deref val4
            let r5 ←
              opening.Opened.close runRunnerInst opened3 start s1
                (Array.make 3#usize [ b1, b2, e3 ]) s2 run1
            ok (r5, tr6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Refusal) residual
            ok (r5, tr6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Refusal) residual
          ok (r4, tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
        ok (r3, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_203
