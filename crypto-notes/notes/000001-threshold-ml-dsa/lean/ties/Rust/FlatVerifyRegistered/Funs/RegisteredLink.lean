-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.Link
import Rust.FlatVerifyRegistered.Funs.LinkPlain
import Rust.FlatVerifyRegistered.Funs.LinkTree
import Rust.FlatVerifyRegistered.Funs.Planes
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.RegisteredPowers
import Rust.FlatVerifyRegistered.Funs.RegisteredRecords
import Rust.FlatVerifyRegistered.Funs.RegisteredTree
import Rust.FlatVerifyRegistered.Funs.Run
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::link::side_weights]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.side_weights
  (word : Slice e.E) : Result (Array e.E 3#usize) := do
  let i := Slice.len word
  let i1 ← i - registered.link.LOG_SIDES
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) word { start := i1 }
  let side ← e.eq_table s
  let i2 ← registered.link.LOG_NODE_ENTRIES + registered.LOG_ENTRY_WORDS
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) word { start := i2, «end» := registered.link.LOG_NODE_WORDS }
  let entries ← e.eq_at s1 0#usize
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) word
      {
        start := registered.link.LOG_NODE_ENTRIES,
        «end» := registered.link.LOG_NODE_WORDS
      }
  let records ← e.eq_at s2 0#usize
  let e1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) side
      0#usize
  let e2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) side
      1#usize
  let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e2 entries
  let e4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) side
      2#usize
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e4 records
  ok (Array.make 3#usize [ e1, e3, e5 ])

/-- [aggregate_flat_verify_registered::registered::link::leaf_values]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.leaf_values
  (point : Slice e.E) (alike : Array e.E 3#usize) (side_one : e.E) :
  Result (e.E × e.E)
  := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) point
      { start := 6#usize }
  let sides1 ← registered.link.side_weights s
  let s1 ← lift (Array.to_slice sides1)
  let e1 ← Array.index_usize alike 0#usize
  let e2 ← Array.index_usize alike 2#usize
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ e1, side_one, e2 ]))
  let e3 ← e.plain.dot s1 s2
  let e4 ← e.E.plus_one e3
  let e5 ← Array.index_usize sides1 0#usize
  let e6 ← Array.index_usize alike 1#usize
  let e7 ← e.E.Insts.CoreOpsArithMulEE.mul e5 e6
  let e8 ← e.E.plus_one e7
  ok (e4, e8)

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Block<'_0>}::shares]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Block.shares
  (self : registered.link.Block) (tree1 : registered.link.Tree) :
  Result ((link.Share fq.F) × (link.Share fp.Fp))
  := do
  let ring ← planes.registered_over_f
  let digest ← planes.digits pins.Form.Whole self.digit_bits
  let s ← registered.link.Tree.block tree1
  let s1 ←
    link.Share.of_planes fq.F.Insts.CoreMarkerCopy ring s self.ring
      self.ring_weights
  let s2 ← registered.link.Tree.block tree1
  let s3 ←
    link.Share.of_planes fp.Fp.Insts.CoreMarkerCopy digest s2 self.digest
      self.digit_weights
  ok (s1, s3)

/-- [aggregate_flat_verify_registered::registered::link::put_squares]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.link.put_squares_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (leaves : Slice e.E)
  (power : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E) × e.E)
    (Slice e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some a =>
    let i1 ← i + a
    let s ← Slice.update leaves i1 power
    let power1 ← e.E.sq power
    ok (cont (iter1, s, power1))

/-- [aggregate_flat_verify_registered::registered::link::put_squares]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.link.put_squares_loop
  (iter : core.ops.range.Range Std.Usize) (leaves : Slice e.E) (i : Std.Usize)
  (power : e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, leaves1, power1) => registered.link.put_squares_loop.body i
      iter1 leaves1 power1)
    (iter, leaves, power)

/-- [aggregate_flat_verify_registered::registered::link::put_squares]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.link.put_squares
  (leaves : Slice e.E) (field : registered.records.Field) (x : e.E) :
  Result (Slice e.E)
  := do
  registered.link.put_squares_loop { start := 0#usize, «end» := field.bits }
    leaves field.at x

/-- [aggregate_flat_verify_registered::registered::link::record_leaves]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.link.record_leaves_loop.body
  (generators : link.plain.Generators) (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some t =>
    let eta ← Array.index_usize generators.eta t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut leaves)
    let f ← registered.records.remainder t
    let s1 ← registered.link.put_squares s f eta
    let leaves1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut leaves1)
    let f1 ← registered.records.quotient t
    let i ← registered.records.modulus t
    let e1 ← e.E.pow eta i
    let s3 ← registered.link.put_squares s2 f1 e1
    let leaves2 := deref_mut_back1 s3
    ok (cont (iter1, leaves2))

/-- [aggregate_flat_verify_registered::registered::link::record_leaves]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.link.record_leaves_loop
  (iter : core.ops.range.Range Std.Usize) (generators : link.plain.Generators)
  (leaves : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, leaves1) => registered.link.record_leaves_loop.body generators
      iter1 leaves1)
    (iter, leaves)

/-- [aggregate_flat_verify_registered::registered::link::record_leaves]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.record_leaves
  (generators : link.plain.Generators) : Result (alloc.vec.Vec e.E) := do
  let i ← 64#usize * registered.records.WORDS
  let e1 ← e.E.ONE
  let leaves ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e1 i
  let i1 ← link.ROW_WORDS
  registered.link.record_leaves_loop { start := 0#usize, «end» := i1 }
    generators leaves

/-- [aggregate_flat_verify_registered::registered::link::alike]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.alike
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (tree1 : registered.link.Tree) (claim : link.LeafClaim)
  (block : registered.link.Block) :
  Result (core.result.Result (Array e.E 3#usize) Refusal)
  := do
  let (ring, digest) ← registered.link.Block.shares block tree1
  let s ← registered.link.Tree.block tree1
  let s1 := alloc.vec.Vec.deref claim.point
  let side ← link.Side.of_block s s1 ring digest
  let leaves ← registered.link.record_leaves claim.generators
  let s2 := alloc.vec.Vec.deref leaves
  let i ← 6#usize + registered.link.LOG_NODE_ENTRIES
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      claim.point { «end» := i }
  let e1 ← e.plain.mle s2 s3
  let records ← e.E.plus_one e1
  let r ← link.Side.sums runRunnerInst side run1 claim.generators
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let first ← Array.index_usize val 0#usize
    let second ← Array.index_usize val 1#usize
    ok (core.result.Result.Ok (Array.make 3#usize [ first, second, records ]))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array e.E 3#usize) (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::link::check_leaves]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.check_leaves
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (tree1 : registered.link.Tree) (claim : link.LeafClaim)
  (block : registered.link.Block) (powers : registered.powers.Rounds)
  (ring : Slice fq.F) (digest : Slice fp.Fp)
  (weights1 : registered.rounds.Weights) :
  Result (core.result.Result Unit Refusal)
  := do
  let r ← registered.link.alike runRunnerInst run1 tree1 claim block
  let s := alloc.vec.Vec.deref claim.point
  let r1 ←
    registered.powers.side_one runRunnerInst run1 tree1 powers s
      claim.generators.eta ring digest weights1
  let r2 ← run.paired r r1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (alike, side_one) := val
    let s1 := alloc.vec.Vec.deref claim.point
    let (a, b) ← registered.link.leaf_values s1 alike side_one
    let e1 ← e.E.Insts.CoreOpsArithMulEE.mul a b
    need_equal e1 claim.value check.Check.Leaves
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::link::split]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.split
  (tr : transcript.whole.Reader) (bits : link.tree.Bits) :
  Result ((core.result.Result (Array e.E 3#usize) Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_es 3#usize tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref bits.word
    let a ← registered.link.side_weights s
    let s1 ← lift (Array.to_slice a)
    let s2 ← lift (Array.to_slice val)
    let e1 ← e.plain.dot s1 s2
    let r1 ← need_equal e1 bits.value check.Check.ThreeSides
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val, tr1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array e.E 3#usize) (core.convert.FromSame Refusal) residual
      ok (r2, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array e.E 3#usize) (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::registered::link::join_sides]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.join_sides
  (tr : transcript.whole.Reader) (nodes : link.tree.Level) :
  Result ((core.result.Result link.tree.Level Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_e tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (side, tr2) ←
      transcript.whole.Reader.draw_es tr1 registered.link.LOG_SIDES
    let e1 ← e.E.ONE
    let s ←
      lift (Array.to_slice (Array.make 4#usize [ val, nodes.value, val, e1 ]))
    let s1 := alloc.vec.Vec.deref side
    let value ← e.plain.mle s s1
    let s2 := alloc.vec.Vec.deref nodes.position
    let s3 := alloc.vec.Vec.deref side
    let v ← joined e.E.Insts.CoreMarkerCopy s2 s3
    ok (core.result.Result.Ok { nodes with position := v, value }, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.tree.Level (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::registered::link::high_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.link.high_sum_loop.body
  (high : Slice (Array Std.U64 5#usize)) (weights1 : alloc.vec.Vec fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some y =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Fp)
        weights1 y
    let a ← Slice.index_usize high y
    let f1 ← fp.Fp.from_words a
    let f2 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::link::high_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.link.high_sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (high : Slice (Array Std.U64 5#usize)) (weights1 : alloc.vec.Vec fp.Fp)
  (sum : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => registered.link.high_sum_loop.body high weights1
      iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::link::high_sum]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.high_sum
  (high : Slice (Array Std.U64 5#usize)) (point : Slice fp.Fp) :
  Result fp.Fp
  := do
  let weights1 ← fp.eq_table point
  let i := Slice.len high
  registered.link.high_sum_loop { start := 0#usize, «end» := i } high weights1
    fp.Fp.ZERO

/-- [aggregate_flat_verify_registered::registered::link::field_at]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.field_at
  (words1 : Slice Std.U64) (bits : Std.Usize) (i : Std.Usize) :
  Result Std.U64
  := do
  let i1 ← bits * i
  let word ← i1 / 64#usize
  let i2 ← bits * i
  let shift ← i2 % 64#usize
  let i3 ← word + 1#usize
  let i4 := Slice.len words1
  let next ←
    if i3 < i4
    then do
         let i5 ← word + 1#usize
         Slice.index_usize words1 i5
    else ok 0#u64
  let i5 ← Slice.index_usize words1 word
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← lift (UScalar.cast .U128 next)
  let i8 ← i7 <<< 64#i32
  let i9 ← lift (i6 ||| i8)
  let i10 ← i9 >>> shift
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 ← 1#u64 <<< bits
  let i13 ← i12 - 1#u64
  ok (i11 &&& i13)

/-- [aggregate_flat_verify_registered::registered::link::high_row]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.link.high_row_loop.body
  (words1 : Slice Std.U64) (bits : Std.Usize) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some t =>
    let i ← fp.DEGREE * y
    let i1 ← i + t
    let i2 ← registered.link.field_at words1 bits i1
    let a ← Array.update row t i2
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::registered::link::high_row]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.link.high_row_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (bits : Std.Usize) (y : Std.Usize) (row : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, row1) => registered.link.high_row_loop.body words1 bits y
      iter1 row1)
    (iter, row)

/-- [aggregate_flat_verify_registered::registered::link::high_row]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.high_row
  (words1 : Slice Std.U64) (bits : Std.Usize) (y : Std.Usize) :
  Result (Array Std.U64 5#usize)
  := do
  let row := Array.repeat 5#usize 0#u64
  registered.link.high_row_loop { start := 0#usize, «end» := fp.DEGREE } words1
    bits y row

/-- [aggregate_flat_verify_registered::registered::link::read_high_bits]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.link.read_high_bits_loop.body
  (tr : transcript.whole.Reader) (words1 : Slice Std.U64) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 5#usize))) (oracle.plain.keyed.Chain × (Slice Std.U64) ×
    (alloc.vec.Vec (Array Std.U64 5#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tr.chain, tr.rest, rows))
  | some y =>
    let a ← registered.link.high_row words1 bits y
    let rows1 ← alloc.vec.Vec.push rows a
    ok (cont (iter1, rows1))

/-- [aggregate_flat_verify_registered::registered::link::read_high_bits]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.link.read_high_bits_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (words1 : Slice Std.U64) (bits : Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 5#usize)) :
  Result (oracle.plain.keyed.Chain × (Slice Std.U64) × (alloc.vec.Vec (Array
    Std.U64 5#usize)))
  := do
  loop
    (fun (iter1, rows1) => registered.link.read_high_bits_loop.body tr words1
      bits iter1 rows1)
    (iter, rows)

/-- [aggregate_flat_verify_registered::registered::link::read_high_bits]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.read_high_bits
  (tr : transcript.whole.Reader) (tree1 : registered.link.Tree) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 5#usize)) Refusal)
    × transcript.whole.Reader)
  := do
  let i ← registered.link.Tree.high_words tree1
  let (r, tr1) ← transcript.whole.Reader.words tr i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let bits ← registered.link.Tree.high_bits tree1
    let i1 ← 1#usize <<< tree1.r
    let (c, s, rows) ←
      registered.link.read_high_bits_loop { start := 0#usize, «end» := i1 } tr1
        val bits (alloc.vec.Vec.new (Array Std.U64 5#usize))
    ok (core.result.Result.Ok rows, { chain := c, rest := s })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U64 5#usize)) (core.convert.FromSame Refusal)
        residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::registered::link::claims]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.claims
  (tree1 : registered.link.Tree) (row : Slice e.E) (word : Slice e.E)
  (bit : Slice e.E) (values : Array e.E 3#usize) :
  Result (link.BitClaim × link.BitClaim × link.BitClaim)
  := do
  let i ← registered.link.Tree.log_nodes tree1
  let i1 ← registered.link.LOG_NODE_WORDS + i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) word { start := registered.link.LOG_NODE_WORDS, «end» := i1 }
  let served ← joined e.E.Insts.CoreMarkerCopy s row
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) word { «end» := registered.link.LOG_NODE_ENTRIES }
  let s2 := alloc.vec.Vec.deref served
  let slot ← joined e.E.Insts.CoreMarkerCopy s1 s2
  let i2 ← registered.link.LOG_NODE_ENTRIES + registered.LOG_ENTRY_WORDS
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) word { start := registered.link.LOG_NODE_ENTRIES, «end» := i2 }
  let all ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s3
  let e1 ← e.E.ONE
  let last ←
    alloc.vec.from_elem e.E.Insts.CoreCloneClone e1 registered.LOG_ENTRY_WORDS
  let s4 ← registered.link.Tree.block tree1
  let s5 := alloc.vec.Vec.deref served
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) word { «end» := registered.link.LOG_NODE_WORDS }
  let v ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone bit
  let e2 ← Array.index_usize values 0#usize
  let bc ← link.BitClaim.new s4 s5 s6 v e2
  let v1 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone slot
  let v2 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone bit
  let e3 ← Array.index_usize values 1#usize
  let v3 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone bit
  let e4 ← Array.index_usize values 2#usize
  ok (bc, { slot := v1, word := all, bit := v2, value := e3 },
    { slot, word := last, bit := v3, value := e4 })

/-- [aggregate_flat_verify_registered::registered::link::rounds]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.rounds
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (tree1 : registered.link.Tree) (grind : Std.U32) (ring : Slice fq.F)
  (digest : Slice fp.Fp) (run1 : T0) :
  Result ((core.result.Result registered.link.Link Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← link.read_rows tr tree1.r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← registered.link.read_high_bits tr1 tree1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ← link.draw_roots runRunnerInst tr2 tree1.r grind true run1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (generators, row) := val2
        let s := alloc.vec.Vec.deref val
        let s1 := alloc.vec.Vec.deref val1
        let v ← link.plain.Generators.roots runRunnerInst generators s s1 run1
        let s2 := alloc.vec.Vec.deref v
        let s3 := alloc.vec.Vec.deref row
        let value ← e.plain.mle s2 s3
        let i ← registered.link.Tree.log_nodes tree1
        let (r3, tr4) ←
          link.tree.dense tr3 i
            { row, position := (alloc.vec.Vec.new e.E), value }
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, tr5) ← registered.link.join_sides tr4 val3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i1 ← registered.link.LOG_NODE_WORDS + 4#usize
            let (r5, tr6) ← link.trees tr5 i1 val4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (bits, leaves) := val5
              let (r6, tr7) ← registered.link.split tr6 bits
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let (r7, tr8) ← link.table tr7 leaves true
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let (point, value1, map) := val7
                  let (r8, tr9) ← registered.powers.read tr8 tree1
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let i2 ← registered.link.Tree.log_places tree1
                    let ring1 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F)
                        ring { start := i2 }
                    let i3 ← registered.link.Tree.log_places tree1
                    let digest1 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice fp.Fp)
                        digest { start := i3 }
                    let s4 := alloc.vec.Vec.deref val1
                    let f ← registered.link.high_sum s4 digest1
                    let i4 ← 1#u128 <<< 64#i32
                    let i5 ← fp.reduce i4
                    let high ← fp.Fp.scale f i5
                    let s5 := alloc.vec.Vec.deref bits.row
                    let s6 := alloc.vec.Vec.deref bits.word
                    let s7 := alloc.vec.Vec.deref bits.bit
                    let (bits1, entries, records) ←
                      registered.link.claims tree1 s5 s6 s7 val6
                    let s8 := alloc.vec.Vec.deref val
                    let f1 ← link.ring_rows s8 ring1
                    let s9 := alloc.vec.Vec.deref val
                    let f2 ← link.digest_rows s9 digest1
                    let f3 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 high
                    ok (core.result.Result.Ok
                      {
                        fold_rows := (f1, f3),
                        bits := bits1,
                        entries,
                        records,
                        leaves := { generators, point, value := value1, map },
                        powers := val8
                      }, tr9)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r9 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        registered.link.Link (core.convert.FromSame Refusal)
                        residual
                    ok (r9, tr9)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      registered.link.Link (core.convert.FromSame Refusal)
                      residual
                  ok (r8, tr8)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    registered.link.Link (core.convert.FromSame Refusal)
                    residual
                ok (r7, tr7)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  registered.link.Link (core.convert.FromSame Refusal) residual
              ok (r6, tr6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                registered.link.Link (core.convert.FromSame Refusal) residual
            ok (r5, tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              registered.link.Link (core.convert.FromSame Refusal) residual
          ok (r4, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            registered.link.Link (core.convert.FromSame Refusal) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          registered.link.Link (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        registered.link.Link (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_registered
