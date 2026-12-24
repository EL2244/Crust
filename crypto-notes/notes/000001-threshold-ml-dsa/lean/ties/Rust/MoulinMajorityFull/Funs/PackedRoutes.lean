-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.PackedDeal
import Rust.MoulinMajorityFull.Funs.PackedGiven
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::routes::reply_read]: loop body 0:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.routes.reply_read_loop.body
  (given : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    let (v, index_mut_back) ← Slice.index_mut_usize «private» place
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) given place
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [moulin_majority_full::packed::routes::reply_read]: loop 0:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.routes.reply_read_loop
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8))
  (given : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => packed.routes.reply_read_loop.body given iter1
      private1)
    (iter, «private»)

/-- [moulin_majority_full::packed::routes::reply_read]:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
def _root_.moulin_majority_full.packed.routes.reply_read
  (field1 : wire.Field) (gives : packed.given.Gives)
  (read : alloc.vec.Vec field.Fp) (own : Slice Std.U8)
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) End) ×
    (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let told ←
    wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar own
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global field1.packing
  let s := alloc.vec.Vec.deref p.reveals
  let s1 := alloc.vec.Vec.deref told
  let r ← packed.given.gave gives s s1 read
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (clear, given, held) := val
    let s2 := alloc.vec.Vec.deref clear
    let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s2
    let i := alloc.vec.Vec.len given
    let private1 ←
      packed.routes.reply_read_loop { start := 0#usize, «end» := i } «private»
        given
    ok (core.result.Result.Ok held, common1, private1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame End)
        residual
    ok (r1, common, «private»)

/-- [moulin_majority_full::packed::routes::reply_decoded]: loop body 0:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.routes.reply_decoded_loop.body
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    let (v, index_mut_back) ← Slice.index_mut_usize «private» place
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) sums place
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [moulin_majority_full::packed::routes::reply_decoded]: loop 0:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.routes.reply_decoded_loop
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => packed.routes.reply_decoded_loop.body sums iter1
      private1)
    (iter, «private»)

/-- [moulin_majority_full::packed::routes::reply_decoded]:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
def _root_.moulin_majority_full.packed.routes.reply_decoded
  (deals : packed.deal.PackedDeals) (dealt1 : packed.deal.Decoded)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec
    Std.U8)))
  := do
  let (sums, told) ← packed.deal.sums_part deals dealt1 0#usize 1#usize
  let i := alloc.vec.Vec.len sums
  let private1 ←
    packed.routes.reply_decoded_loop { start := 0#usize, «end» := i } «private»
      sums
  let s := alloc.vec.Vec.deref told
  let v ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret, private1)

/-- [moulin_majority_full::packed::routes::sums_again_decoded]: loop body 0:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.routes.sums_again_decoded_loop.body
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    let (v, index_mut_back) ← Slice.index_mut_usize «private» place
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) sums place
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [moulin_majority_full::packed::routes::sums_again_decoded]: loop 0:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.routes.sums_again_decoded_loop
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => packed.routes.sums_again_decoded_loop.body sums
      iter1 private1)
    (iter, «private»)

/-- [moulin_majority_full::packed::routes::sums_again_decoded]:
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
def _root_.moulin_majority_full.packed.routes.sums_again_decoded
  (deals : packed.deal.PackedDeals) (dealt1 : packed.deal.Decoded)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let (sums, _) ← packed.deal.sums_part deals dealt1 0#usize 1#usize
  let i := alloc.vec.Vec.len sums
  packed.routes.sums_again_decoded_loop { start := 0#usize, «end» := i }
    «private» sums

end moulin_majority_full
