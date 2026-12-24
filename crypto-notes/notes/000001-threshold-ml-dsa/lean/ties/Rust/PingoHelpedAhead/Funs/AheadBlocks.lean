-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.PingoHelpedAhead.Funs.Ahead
import Rust.PingoHelpedAhead.Funs.AheadBinary
import Rust.PingoHelpedAhead.Funs.AheadFold
import Rust.PingoHelpedAhead.Funs.AheadValues
import Rust.PingoHelpedAhead.Funs.CoreSrcTuple
import Rust.Std.Extra.SwapRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::blocks::{impl zeroize::Zeroize for glaze_helped::ahead::blocks::Series}::zeroize]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Series.Insts.ZeroizeZeroize.zeroize
  (self : ahead.blocks.Series) : Result ahead.blocks.Series := do
  ok ahead.blocks.Series.Spent

/-- Trait implementation: [glaze_helped::ahead::blocks::{impl zeroize::Zeroize for glaze_helped::ahead::blocks::Series}]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.blocks.Series.Insts.ZeroizeZeroize : zeroize.Zeroize
  ahead.blocks.Series := {
  zeroize := ahead.blocks.Series.Insts.ZeroizeZeroize.zeroize
}

/-- [glaze_helped::ahead::blocks::{impl zeroize::Zeroize for glaze_helped::ahead::blocks::Block}::zeroize]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Block.Insts.ZeroizeZeroize.zeroize
  (self : ahead.blocks.Block) : Result ahead.blocks.Block := do
  ok ahead.blocks.Block.Used

/-- Trait implementation: [glaze_helped::ahead::blocks::{impl zeroize::Zeroize for glaze_helped::ahead::blocks::Block}]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.blocks.Block.Insts.ZeroizeZeroize : zeroize.Zeroize
  ahead.blocks.Block := {
  zeroize := ahead.blocks.Block.Insts.ZeroizeZeroize.zeroize
}

/-- [glaze_helped::ahead::blocks::take]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.take
  (ready : ahead.pool.Ready) (r : pingo.wire.Reader) :
  Result ((core.result.Result (Std.Usize × ahead.blocks.Block) pingo.Abort) ×
    ahead.pool.Ready × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len ready.pool.blocks
    if val >= i
    then ok (core.result.Result.Err pingo.Abort.Refused, ready, r2)
    else
      let (b, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          ahead.blocks.Block) ready.pool.blocks val
      let (b1, b2) := core.mem.replace b ahead.blocks.Block.Used
      let v := index_mut_back b2
      ok (core.result.Result.Ok (val, b1),
        { ready with pool := { ready.pool with blocks := v } }, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × ahead.blocks.Block) (core.convert.FromSame pingo.Abort)
        residual
    ok (r3, ready, r2)

/-- [glaze_helped::ahead::blocks::steer_all]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.steer_all_loop.body
  (key1 : key.Key) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (void : Slice Bool) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option glaze.steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option glaze.steer.Pick))) (alloc.vec.Vec (Option glaze.steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let i ← 6#usize * k
    let i1 ← 6#usize * k
    let i2 ← i1 + 6#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U16 256#usize)) cells { start := i, «end» := i2 }
    let pick ← pingo.steer.steer g.steering mu s t
    let b ← Slice.index_usize void k
    let pick1 ← if b
                then ok none
                else ok pick
    let out1 ← alloc.vec.Vec.push out pick1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::blocks::steer_all]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.steer_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (void : Slice Bool) (t : Std.Usize)
  (out : alloc.vec.Vec (Option glaze.steer.Pick)) :
  Result (alloc.vec.Vec (Option glaze.steer.Pick))
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.steer_all_loop.body key1 mu cells void t
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::steer_all]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.steer_all
  (key1 : key.Key) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (void : Slice Bool) (t : Std.Usize)
  :
  Result (alloc.vec.Vec (Option glaze.steer.Pick))
  := do
  let i := Slice.len void
  let out := alloc.vec.Vec.with_capacity (Option glaze.steer.Pick) i
  let i1 := Slice.len void
  ahead.blocks.steer_all_loop { start := 0#usize, «end» := i1 } key1 mu cells
    void t out

/-- [glaze_helped::ahead::blocks::spend]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.spend_loop.body
  (iter : core.ops.range.Range Std.Usize) (ready : ahead.pool.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.pool.Ready)
    ahead.pool.Ready)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ready)
  | some b =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ahead.blocks.Block) ready.pool.blocks b
    let v := index_mut_back ahead.blocks.Block.Used
    ok (cont (iter1, { ready with pool := { ready.pool with blocks := v } }))

/-- [glaze_helped::ahead::blocks::spend]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.spend_loop
  (iter : core.ops.range.Range Std.Usize) (ready : ahead.pool.Ready) :
  Result ahead.pool.Ready
  := do
  loop
    (fun (iter1, ready1) => ahead.blocks.spend_loop.body iter1 ready1)
    (iter, ready)

/-- [glaze_helped::ahead::blocks::spend]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.spend
  (ready : ahead.pool.Ready) (z : ahead.Sizes) (s : Std.Usize) :
  Result (ahead.blocks.Series × ahead.pool.Ready)
  := do
  let i ← s * z.blocks
  let i1 ← s + 1#usize
  let i2 ← i1 * z.blocks
  let ready1 ← ahead.blocks.spend_loop { start := i, «end» := i2 } ready
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      ahead.blocks.Series) ready1.pool.series s
  let (s2, s3) := core.mem.replace s1 ahead.blocks.Series.Spent
  let v := index_mut_back s3
  ok (s2, { ready1 with pool := { ready1.pool with series := v } })

/-- [glaze_helped::ahead::blocks::own_values]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.own_values
  (key1 : key.Key) (ready : ahead.pool.Ready) (s : Std.Usize) :
  Result ahead.blocks.Own
  := do
  let p ← session.parts key1
  let screens ← ahead.values.Held.screens ready.pool.held p s
  let (prime, binary) ← ahead.values.Held.of_series ready.pool.held p s screens
  ok { prime, binary, screens }

/-- [glaze_helped::ahead::blocks::among]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.among
  (z : ahead.Sizes) (place : Std.Usize) :
  Result (pingo.field.Fe × Std.U8)
  := do
  let v ← pingo.seeds.lagrange z.signers
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v place
  let i ← ahead.binary.lagrange z.signers place
  ok (f, i)

/-- [glaze_helped::ahead::blocks::staged]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.staged
  (vw : Array Std.U8 64#usize) (step : Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice vw)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  alloc.vec.Vec.push out step

/-- [glaze_helped::ahead::blocks::halves]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.halves_loop.body
  (sums : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (entries : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (Slice Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some l =>
    let i ← Array.index_usize sums l
    let i1 ← i >>> 1#i32
    let i2 ← pingo.params.at.HALVES + l
    let i3 ← lift (UScalar.hcast .I128 i1)
    let s ← Slice.update entries i2 i3
    ok (cont (iter1, s))

/-- [glaze_helped::ahead::blocks::halves]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.halves_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 13#usize)
  (entries : Slice Std.I128) :
  Result (Slice Std.I128)
  := do
  loop
    (fun (iter1, entries1) => ahead.blocks.halves_loop.body sums iter1
      entries1)
    (iter, entries)

/-- [glaze_helped::ahead::blocks::halves]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.blocks.halves
  (sums : Array Std.U16 13#usize) (entries : Slice Std.I128) :
  Result (Slice Std.I128)
  := do
  ahead.blocks.halves_loop
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } sums entries

/-- [glaze_helped::ahead::blocks::lifted]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.lifted_loop0.body
  (kappa : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) out
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I128 i)
    let f ← pingo.field.Fe.signed i1
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::blocks::lifted]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.lifted_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 128#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.lifted_loop0.body kappa iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::lifted]: loop body 1:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.lifted_loop1.body
  (sums : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) out
    let i ← Array.index_usize sums l
    let i1 ← lift (UScalar.cast .U64 i)
    let f ← pingo.field.Fe.small i1
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::blocks::lifted]: loop 1:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.lifted_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 13#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.lifted_loop1.body sums iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::lifted]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.lifted
  (kappa : Array Std.I64 128#usize) (sums : Array Std.U16 13#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  let i ← pingo.params.KAPPA + pingo.params.SCORE_BITS
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let out1 ←
    ahead.blocks.lifted_loop0 { start := 0#usize, «end» := pingo.params.KAPPA }
      kappa out
  ahead.blocks.lifted_loop1
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } sums out1

/-- [glaze_helped::ahead::blocks::folded]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.folded
  (z : ahead.Sizes) (basis : ahead.fold.Basis) (claim : pingo.relation.Claim)
  (h : Array Std.U8 64#usize) (masks : Slice pingo.field.Fe) :
  Result ((alloc.vec.Vec pingo.field.Fe) × (Option (pingo.relation.Claim ×
    (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)))))
  := do
  let i ← ahead.Sizes.folds z
  let last ← i - 1#usize
  if z.coin
  then
    let shown ← ahead.fold.Basis.values basis claim masks
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        pingo.field.Fe) masks { start := ahead.fold.POINTS, «end» := last }
    let v ← alloc.slice.Slice.to_vec pingo.field.Fe.Insts.CoreCloneClone s
    let z1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) v
    ok (shown, some (claim, z1))
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice pingo.field.Fe) masks
        { «end» := last }
    let v ← ahead.fold.halve claim h s
    ok (v, none)

/-- [glaze_helped::ahead::blocks::add_path]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.add_path_loop.body
  (path : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize path i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::blocks::add_path]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.add_path_loop
  (iter : core.ops.range.Range Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.add_path_loop.body path iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::add_path]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.add_path
  (path : Slice (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len path
  ahead.blocks.add_path_loop { start := 0#usize, «end» := i } path out

/-- [glaze_helped::ahead::blocks::add_gap]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.add_gap
  (z : ahead.Sizes) (held : ahead.values.Held) (s : Std.Usize)
  (coin : pingo.field.Fe) (weights : Slice pingo.field.Fe)
  (weight : pingo.field.Fe) (prime : Slice pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  if z.coin
  then
    let f ← Slice.index_usize prime 0#usize
    let f1 ← Slice.index_usize weights z.signers
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 weight
    let f3 ← ahead.values.Held.gap held s coin
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f2 f3
    let f5 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f4
    Slice.update prime 0#usize f5
  else ok prime

/-- [glaze_helped::ahead::blocks::toward]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.toward_loop.body
  (own : ahead.blocks.Own) (e : pingo.field.Fe) (other : ahead.binary.Big)
  (weight : pingo.field.Fe) (small : Std.U8) (tail : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (prime : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (twin : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe)) × (zeroize.Zeroizing (alloc.vec.Vec
    ahead.binary.Big))) ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (prime, twin))
  | some a =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) prime
    let f ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul e weight
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) own.screens.prime
    let i ← 1#usize + a
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) own.prime
    let i1 ← tail + a
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v2 i1
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f2 f3
    let v3 ← alloc.vec.Vec.push v f4
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) twin
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) own.screens.binary
    let i2 ← 1#usize + a
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v5 i2
    let b1 ← ahead.binary.Big.times other b
    let b2 ← ahead.binary.Big.scale b1 small
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) own.binary
    let i3 ← 1#usize + a
    let b3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v6 i3
    let b4 ← ahead.binary.Big.plus b2 b3
    let v7 ← alloc.vec.Vec.push v4 b4
    let twin1 := deref_mut_back1 v7
    let prime1 := deref_mut_back v3
    ok (cont (iter1, prime1, twin1))

/-- [glaze_helped::ahead::blocks::toward]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.toward_loop
  (iter : core.ops.range.Range Std.Usize) (own : ahead.blocks.Own)
  (e : pingo.field.Fe) (other : ahead.binary.Big) (weight : pingo.field.Fe)
  (small : Std.U8) (tail : Std.Usize)
  (prime : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (twin : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)))
  := do
  loop
    (fun (iter1, prime1, twin1) => ahead.blocks.toward_loop.body own e other
      weight small tail iter1 prime1 twin1)
    (iter, prime, twin)

/-- [glaze_helped::ahead::blocks::toward]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.toward
  (z : ahead.Sizes) (place : Std.Usize) (own : ahead.blocks.Own)
  (e : pingo.field.Fe) (other : ahead.binary.Big) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) ×
    (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)))
  := do
  let p ← ahead.blocks.among z place
  let i ← ahead.Sizes.places z
  let tail ← z.signers * i
  let (weight, small) := p
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe z.signers
  let prime ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let v1 := alloc.vec.Vec.with_capacity ahead.binary.Big z.signers
  let twin ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) v1
  ahead.blocks.toward_loop { start := 0#usize, «end» := z.signers } own e other
    weight small tail prime twin

/-- [glaze_helped::ahead::blocks::plain_response]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.plain_response_loop.body
  (share : Slice (Array Std.U32 256#usize))
  (nonce1 : Slice (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        out
    let a ← Slice.index_usize share l
    let a1 ← mldsa.ring.multiply c a
    let v1 ← alloc.vec.Vec.push v a1
    let out1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        out1
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v2 l
    let a3 ← Slice.index_usize nonce1 l
    let a4 ← mldsa.ring.add_assign a2 a3
    let v3 := index_mut_back a4
    let out2 := deref_mut_back1 v3
    ok (cont (iter1, out2))

/-- [glaze_helped::ahead::blocks::plain_response]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.plain_response_loop
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.U32 256#usize))
  (nonce1 : Slice (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.plain_response_loop.body share nonce1 c
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::plain_response]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.plain_response
  (hash : Array Std.U8 48#usize) (share : Slice (Array Std.U32 256#usize))
  (nonce1 : Slice (Array Std.U32 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let s ← lift (Array.to_slice hash)
  let (c, _) ← pingo.names.challenge s
  let v := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  ahead.blocks.plain_response_loop { start := 0#usize, «end» := 5#usize } share
    nonce1 c out

/-- [glaze_helped::ahead::blocks::add_masks]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.add_masks_loop.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (vw : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (response : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done response)
  | some a =>
    if a != i
    then
      let s3 ← lift (Array.to_slice vw)
      let s4 ←
        ahead.values.with { d, set := s, place := i, seeds := s1, pairs := s2 }
          a (Rust.toStr "pingo/mask") s3
      let (_, response1) ← pingo.names.shift s4 (a > i) response
      ok (cont (iter1, response1))
    else ok (cont (iter1, response))

/-- [glaze_helped::ahead::blocks::add_masks]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.add_masks_loop
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (vw : Array Std.U8 64#usize)
  (response : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, response1) => ahead.blocks.add_masks_loop.body d s i s1 s2 vw
      iter1 response1)
    (iter, response)

/-- [glaze_helped::ahead::blocks::add_masks]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.blocks.add_masks
  (p : pingo.engine.Parts) (signers : Std.Usize) (vw : Array Std.U8 64#usize)
  (response : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  ahead.blocks.add_masks_loop { start := 0#usize, «end» := signers } 
    p.d p.set p.place p.seeds p.pairs vw response

/-- [glaze_helped::ahead::blocks::add_response]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.add_response_loop.body
  (response : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize response l
    let s ← lift (Array.to_slice a)
    let out1 ← pingo.wire.pack s 23#u32 out
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::blocks::add_response]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.add_response_loop
  (iter : core.ops.range.Range Std.Usize)
  (response : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.add_response_loop.body response iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::add_response]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.blocks.add_response
  (response : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  ahead.blocks.add_response_loop { start := 0#usize, «end» := 5#usize }
    response out

/-- [glaze_helped::ahead::blocks::PAD]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.blocks.PAD : Str := Rust.toStr "pingo/helped-pad-p"

/-- [glaze_helped::ahead::blocks::TWIN]
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.blocks.TWIN : Str := Rust.toStr "pingo/helped-pad-l"

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::ahead]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.ahead
  (self : ahead.pool.Pool) (s : Std.Usize) :
  Result ((core.result.Result Unit pingo.Abort) × ahead.pool.Pool)
  := do
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    if s >= self.z.series
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ahead.blocks.Series) ready.pool.series s
      let b : Bool ←
        match s1 with
        | ahead.blocks.Series.Open _ o =>
          match o with
          | none => ok true
          | some _ => ok false
        | ahead.blocks.Series.Spent => ok false
      if b
      then
        let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
        let own ← ahead.blocks.own_values k ready s
        let (s2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            ahead.blocks.Series) ready.pool.series s
        match s2 with
        | ahead.blocks.Series.Open p _ =>
          let v := index_mut_back (ahead.blocks.Series.Open p (some own))
          ok (core.result.Result.Ok (),
            {
              self
                with
                stage :=
                  (ahead.pool.Stage.Ready
                    { ready with pool := { ready.pool with series := v } })
            })
        | ahead.blocks.Series.Spent =>
          let v := index_mut_back ahead.blocks.Series.Spent
          ok (core.result.Result.Ok (),
            {
              self
                with
                stage :=
                  (ahead.pool.Stage.Ready
                    { ready with pool := { ready.pool with series := v } })
            })
      else ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::close]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.Pool.close_loop.body
  (v : alloc.vec.Vec ahead.blocks.Block)
  (iter : core.ops.range.Range Std.Usize) (live : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some other =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.blocks.Block) v other
    let b1 : Bool ←
      match b with
      | ahead.blocks.Block.Rooted _ => ok false
      | ahead.blocks.Block.Committed _ => ok false
      | ahead.blocks.Block.Bound _ _ => ok false
      | ahead.blocks.Block.Scored _ _ => ok false
      | ahead.blocks.Block.Proved _ => ok false
      | ahead.blocks.Block.Coined _ _ => ok false
      | ahead.blocks.Block.Folded _ _ => ok false
      | ahead.blocks.Block.Opened _ => ok false
      | ahead.blocks.Block.Used => ok true
    ok (cont (iter1, live || (¬ b1)))

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::close]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.Pool.close_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ahead.blocks.Block) (live : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, live1) => ahead.blocks.Pool.close_loop.body v iter1 live1)
    (iter, live)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::close]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.close
  (self : ahead.pool.Pool) (b : Std.Usize) : Result ahead.pool.Pool := do
  match self.stage with
  | ahead.pool.Stage.Named _ _ => ok self
  | ahead.pool.Stage.Engines _ => ok self
  | ahead.pool.Stage.Rooted _ _ => ok self
  | ahead.pool.Stage.Tossed _ _ _ => ok self
  | ahead.pool.Stage.Echoed _ => ok self
  | ahead.pool.Stage.Ready ready =>
    let i := alloc.vec.Vec.len ready.pool.blocks
    if b < i
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          ahead.blocks.Block) ready.pool.blocks b
      let s ← b / self.z.blocks
      let i1 ← s * self.z.blocks
      let i2 ← s + 1#usize
      let i3 ← i2 * self.z.blocks
      let v := index_mut_back ahead.blocks.Block.Used
      let live ←
        ahead.blocks.Pool.close_loop { start := i1, «end» := i3 } v false
      if live
      then
        ok
          {
            self
              with
              stage :=
                (ahead.pool.Stage.Ready
                  { ready with pool := { ready.pool with blocks := v } })
          }
      else
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            ahead.blocks.Series) ready.pool.series s
        let v1 := index_mut_back1 ahead.blocks.Series.Spent
        ok
          {
            self
              with
              stage :=
                (ahead.pool.Stage.Ready
                  {
                    ready
                      with
                      pool := { ready.pool with series := v1, blocks := v }
                  })
          }
    else ok self
  | ahead.pool.Stage.Ended => ok self

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]: loop body 1:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.Pool.commit_loop0_loop0.body
  (k : Std.Usize) (nonce1 : glaze.nonce.Nonce)
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    glaze.nonce.Nonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cells, nonce1))
  | some x =>
    let i ← pingo.names.CELLS
    let i1 ← k * i
    let «at» ← i1 + x
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) cells
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let i3 ← x / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        256#usize)) nonce1.cells i3
    let i4 ← x % 256#usize
    let i5 ← Array.index_usize a i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i2 + i6
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) cells
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 «at»
    let i8 ← lift (i7 &&& 1023#u32)
    let v2 := index_mut_back i8
    let cells1 := deref_mut_back v2
    ok (cont (iter1, cells1))

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]: loop 1:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.Pool.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (nonce1 : glaze.nonce.Nonce) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × glaze.nonce.Nonce)
  := do
  loop
    (fun (iter1, cells1) => ahead.blocks.Pool.commit_loop0_loop0.body k nonce1
      iter1 cells1)
    (iter, cells)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]: loop body 2:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.Pool.commit_loop0_loop1.body
  (nonce1 : glaze.nonce.Nonce) (iter : core.ops.range.Range Std.Usize)
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        first
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) nonce1.y l
    let a1 ← glaze.fips.reduce a
    let v1 ← alloc.vec.Vec.push v a1
    let first1 := deref_mut_back v1
    ok (cont (iter1, first1))

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]: loop 2:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.Pool.commit_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (nonce1 : glaze.nonce.Nonce)
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, first1) => ahead.blocks.Pool.commit_loop0_loop1.body nonce1
      iter1 first1)
    (iter, first)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.Pool.commit_loop0.body
  (a : Array Std.U8 64#usize) (b : Std.Usize) (g : key.Group)
  (party : Std.Usize) (turn : key.Turn)
  (fixed : alloc.vec.Vec pingo.latent.Fixed)
  (iter : core.ops.range.Range Std.Usize) (draw : glaze.draw.Draw)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent)) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))) ×
    (alloc.vec.Vec glaze.latent.Latent)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cells, void, nonces, latents))
  | some k =>
    let twist ← pingo.latent.twist a b k party
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.latent.Fixed) fixed k
    let (latent, draw1) ← pingo.latent.draw draw f twist
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I128) latent.g { «end» := 256#usize }
    let (nonce1, draw2) ← nonce.build draw1 g.samplers g.public turn.shape s
    let i ← pingo.names.CELLS
    let (cells1, nonce2) ←
      ahead.blocks.Pool.commit_loop0_loop0 { start := 0#usize, «end» := i }
        cells k nonce1
    let v := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
    let first ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v
    let first1 ←
      ahead.blocks.Pool.commit_loop0_loop1
        { start := 0#usize, «end» := 5#usize } nonce2 first
    let bad ← pingo.latent.Twist.void twist
    let void1 ← alloc.vec.Vec.push void bad
    let latents1 ← alloc.vec.Vec.push latents latent
    let nonces1 ← alloc.vec.Vec.push nonces first1
    ok (cont (iter1, draw2, cells1, void1, nonces1, latents1))

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.Pool.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (b : Std.Usize) (g : key.Group) (party : Std.Usize) (turn : key.Turn)
  (fixed : alloc.vec.Vec pingo.latent.Fixed) (draw : glaze.draw.Draw)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent))
  := do
  loop
    (fun (iter1, draw1, cells1, void1, nonces1, latents1) =>
      ahead.blocks.Pool.commit_loop0.body a b g party turn fixed iter1 draw1
      cells1 void1 nonces1 latents1)
    (iter, draw, cells, void, nonces, latents)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::commit]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.commit
  (self : ahead.pool.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | ahead.blocks.Block.Rooted seed =>
        let r3 ← pingo.wire.Reader.done r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let party ← key.Key.party key1
          let r4 ← session.turn_of key1 0#usize
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let a ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) seed
            let (fixed, salts) ←
              session.fix key1 ready1.pool.pid b a self.z.attempts
            let draw ←
              session.draws key1 ready1.pool.pid b session.DRAW_COMMIT fresh
            let a1 := Array.repeat 48#usize 0#u8
            let z ←
              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 48#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
            let (a2, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let (s, index_mut_back) ←
              core.array.Array.index_mut (core.ops.index.IndexMutSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
            let (draw1, s1) ← glaze.draw.Draw.fill draw s
            let s2 ← lift (Array.to_slice (Array.make 2#usize [ b, party ]))
            let v ← pingo.names.input ready1.pool.pid s2
            let s3 := alloc.vec.Vec.deref v
            let a3 := index_mut_back s1
            let sd := deref_mut_back a3
            let a4 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) sd
            let (cm, cells) ← pingo.names.commit s3 a4 self.z.attempts
            let cm1 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                cm
            let cells1 ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                cells
            let latents :=
              alloc.vec.Vec.with_capacity glaze.latent.Latent self.z.attempts
            let (cells2, void, nonces, latents1) ←
              ahead.blocks.Pool.commit_loop0
                { start := 0#usize, «end» := self.z.attempts } ready1.tr b g
                party val1 fixed draw1 cells1 (alloc.vec.Vec.new Bool)
                (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec (Array
                Std.U32 256#usize)))) latents
            let s4 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
            let input ← pingo.names.input ready1.pool.pid s4
            let s5 := alloc.vec.Vec.deref input
            let v1 ←
              pingo.seeds.Seeds.bit_sums key1.seeds s5 self.z.signers
                key1.place self.z.attempts
            let sums ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 13#usize (zeroize.Zeroize.Blanket
                U16.Insts.ZeroizeDefaultIsZeroes))) v1
            let i ← pingo.names.CELL_BYTES
            let i1 ← self.z.attempts * i
            let i2 ← 64#usize + i1
            let out := alloc.vec.Vec.with_capacity Std.U8 i2
            let s6 ← lift (Array.to_slice cm1)
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) cells2
            let s7 := alloc.vec.Vec.deref v2
            let out2 ← pingo.wire.pack s7 10#u32 out1
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                ahead.blocks.Block) ready1.pool.blocks b
            let v3 :=
              index_mut_back1 (ahead.blocks.Block.Committed
                {
                  fixed,
                  salts,
                  void,
                  latents := latents1,
                  nonces,
                  sums,
                  sd,
                  cm := cm1
                })
            ok (core.result.Result.Ok out2,
              {
                self
                  with
                  stage :=
                    (ahead.pool.Stage.Ready
                      { ready1 with pool := { ready1.pool with blocks := v3 } })
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r5, { self with stage := (ahead.pool.Stage.Ready ready1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r4, { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::approve]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.approve
  (self : ahead.pool.Pool) (request : Slice Std.U8)
  (approval : ahead.blocks.Approval) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) approval.did ()
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g.did ()
  let b ←
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1
  if b
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) approval.kid ()
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) g1.kid ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s2 s3
    if b1
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
          Std.Usize) approval.set ()
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
          Std.Usize) key1.set ()
      let b2 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqUsize) s4 s5
      if b2
      then ok (core.result.Result.Err pingo.Abort.Refused, self)
      else
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.Usize) approval.signers ()
        let s7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.Usize) key1.active ()
        let b3 ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqUsize) s6 s7
        if b3
        then ok (core.result.Result.Err pingo.Abort.Refused, self)
        else
          let i ← key.Key.party key1
          if approval.party != i
          then ok (core.result.Result.Err pingo.Abort.Refused, self)
          else
            match self.stage with
            | ahead.pool.Stage.Named _ _ =>
              ok (core.result.Result.Err pingo.Abort.Refused, self)
            | ahead.pool.Stage.Engines _ =>
              ok (core.result.Result.Err pingo.Abort.Refused, self)
            | ahead.pool.Stage.Rooted _ _ =>
              ok (core.result.Result.Err pingo.Abort.Refused, self)
            | ahead.pool.Stage.Tossed _ _ _ =>
              ok (core.result.Result.Err pingo.Abort.Refused, self)
            | ahead.pool.Stage.Echoed _ =>
              ok (core.result.Result.Err pingo.Abort.Refused, self)
            | ahead.pool.Stage.Ready ready =>
              let r ← pingo.wire.Reader.new request
              let (r1, ready1, r2) ← ahead.blocks.take ready r
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (b4, block) := val
                match block with
                | ahead.blocks.Block.Rooted _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Committed drawn =>
                  let g2 ←
                    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                      key1.group
                  let s8 := alloc.vec.Vec.deref approval.ctx
                  let s9 := alloc.vec.Vec.deref approval.message
                  let mu ← mldsa.hash.mu g2.public.tr s8 s9
                  let r3 ← core.option.Option.ok_or mu pingo.Abort.Refused
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf1 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let i1 ← 64#usize * self.z.signers
                    let (r4, r5) ← pingo.wire.Reader.take r2 i1
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf2 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      let i2 ← pingo.names.CELL_BYTES
                      let i3 ← self.z.attempts * i2
                      let (r6, r7) ← pingo.wire.Reader.take r5 i3
                      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
                      match cf3 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        let r8 ← pingo.wire.Reader.done r7
                        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let i4 ← 64#usize * key1.place
                          let i5 ← 64#usize * key1.place
                          let i6 ← i5 + 64#usize
                          let s10 ←
                            core.slice.index.Slice.index
                              (core.slice.index.SliceIndexRangeUsizeSlice
                              Std.U8) val2 { start := i4, «end» := i6 }
                          let s11 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFullSlice
                              Std.U8)) drawn.cm ()
                          let b5 ←
                            core.cmp.PartialEq.ne.trait_default
                              (Slice.Insts.CoreCmpPartialEqSlice
                              core.cmp.PartialEqU8) s10 s11
                          if b5
                          then
                            ok (core.result.Result.Err pingo.Abort.Refused,
                              {
                                self
                                  with
                                  stage := (ahead.pool.Stage.Ready ready1)
                              })
                          else
                            let a ← pingo.names.sum ready1.pool.pid b4 val3
                            let ct1 ←
                              pingo.names.content ready1.tr b4 val1 val2 a
                            let a1 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (Array.Insts.ZeroizeZeroize 48#usize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes)) drawn.sd
                            let s12 ← lift (Array.to_slice a1)
                            let out ←
                              alloc.slice.Slice.to_vec core.clone.CloneU8 s12
                            let v ←
                              alloc.slice.Slice.to_vec core.clone.CloneU8 val2
                            let v1 ←
                              alloc.slice.Slice.to_vec core.clone.CloneU8 val3
                            let (_, index_mut_back) ←
                              alloc.vec.Vec.index_mut
                                (core.slice.index.SliceIndexUsizeSlice
                                ahead.blocks.Block) ready1.pool.blocks b4
                            let v2 :=
                              index_mut_back (ahead.blocks.Block.Bound drawn
                                { ct := ct1, mu := val1, cms := v, padded := v1
                                })
                            ok (core.result.Result.Ok out,
                              {
                                self
                                  with
                                  stage :=
                                    (ahead.pool.Stage.Ready
                                      {
                                        ready1
                                          with
                                          pool :=
                                            { ready1.pool with blocks := v2 }
                                      })
                              })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r9 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              (alloc.vec.Vec Std.U8) (core.convert.FromSame
                              pingo.Abort) residual
                          ok (r9,
                            {
                              self
                                with
                                stage := (ahead.pool.Stage.Ready ready1)
                            })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r8 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            pingo.Abort) residual
                        ok (r8,
                          { self with stage := (ahead.pool.Stage.Ready ready1)
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r6 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          pingo.Abort) residual
                      ok (r6,
                        { self with stage := (ahead.pool.Stage.Ready ready1) })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r4 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        pingo.Abort) residual
                    ok (r4,
                      { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Bound _ _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Scored _ _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Proved _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Coined _ _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Folded _ _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Opened _ =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
                | ahead.blocks.Block.Used =>
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    { self with stage := (ahead.pool.Stage.Ready ready1) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
            | ahead.pool.Stage.Ended =>
              ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::score]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.Pool.score_loop.body
  (v : alloc.vec.Vec ahead.blocks.Block) (b : Std.Usize)
  (v1 : alloc.vec.Vec pingo.latent.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec glaze.latent.Latent)
  (v4 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize))))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize)))
  (z2 : zeroize.Zeroizing (Array Std.U8 48#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (d : pingo.params.Derived) (turn : key.Turn)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (draw : glaze.draw.Draw)
  (scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (v5 : alloc.vec.Vec Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec Std.U16) ×
    (alloc.vec.Vec Std.U8)) ((core.result.Result (alloc.vec.Vec Std.U8)
    pingo.Abort) × (alloc.vec.Vec ahead.blocks.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ahead.blocks.Block) v b
    let v6 :=
      index_mut_back (ahead.blocks.Block.Scored
        {
          fixed := v1,
          salts := z,
          void := v2,
          latents := v3,
          nonces := v4,
          sums := z1,
          sd := z2,
          cm := a
        } { ct := a1, picks, scores, sent := v5 })
    ok (done (core.result.Result.Ok out, v6))
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        glaze.steer.Pick)) picks k
    match o1 with
    | none =>
      let a2 ← lift (core.num.U16.to_le_bytes 0#u16)
      let s ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let (v6, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) scores
      let v7 ← alloc.vec.Vec.push v6 0#i64
      let v8 ← alloc.vec.Vec.push v5 0#u16
      let scores1 := deref_mut_back v7
      ok (cont (iter1, draw, scores1, v8, out1))
    | some p =>
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze.latent.Latent) v3 k
      let (o2, draw1) ← pingo.score.rounded draw d turn.shape.kappa p.c l
      let r ← core.option.Option.ok_or o2 pingo.Abort.Own
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            13#usize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes))) z1
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U16 13#usize)) v6 k
        let mask ← pingo.seeds.mask_of a2
        let i ← lift (IScalar.hcast .U16 val)
        let i1 ← lift (core.num.U16.wrapping_sub i mask)
        let i2 ← 1#u16 <<< pingo.params.SCORE_BITS
        let i3 ← i2 - 1#u16
        let i4 ← lift (i1 &&& i3)
        let o3 ← ct.open core.marker.CopyU16 i4
        let a3 ← lift (core.num.U16.to_le_bytes o3)
        let s ← lift (Array.to_slice a3)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        let (v7, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) scores
        let v8 ← alloc.vec.Vec.push v7 val
        let v9 ← alloc.vec.Vec.push v5 o3
        let scores1 := deref_mut_back v8
        ok (cont (iter1, draw1, scores1, v9, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (done (r1, v))

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::score]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.Pool.score_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ahead.blocks.Block) (b : Std.Usize)
  (v1 : alloc.vec.Vec pingo.latent.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec glaze.latent.Latent)
  (v4 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize))))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize)))
  (z2 : zeroize.Zeroizing (Array Std.U8 48#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (d : pingo.params.Derived) (turn : key.Turn)
  (draw : glaze.draw.Draw) (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (v5 : alloc.vec.Vec Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    (alloc.vec.Vec ahead.blocks.Block))
  := do
  loop
    (fun (iter1, draw1, scores1, v6, out1) => ahead.blocks.Pool.score_loop.body
      v b v1 z v2 v3 v4 z1 z2 a a1 d turn picks iter1 draw1 scores1 v6 out1)
    (iter, draw, scores, v5, out)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::score]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.score
  (self : ahead.pool.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | ahead.blocks.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound drawn bound =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let r3 ← session.turn_of key1 0#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r4, r5) ← session.arrays 48#usize r2 self.z.signers
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r6 ← pingo.wire.Reader.done r5
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s := alloc.vec.Vec.deref key1.active
              let s1 := alloc.vec.Vec.deref bound.cms
              let s2 := alloc.vec.Vec.deref bound.padded
              let s3 := alloc.vec.Vec.deref val2
              let r7 ← pingo.names.open ready1.pool.pid b s s1 s2 s3
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let s4 := alloc.vec.Vec.deref val3
                let s5 := alloc.vec.Vec.deref drawn.void
                let picks ←
                  ahead.blocks.steer_all key1 bound.mu s4 s5 self.z.signers
                let draw ←
                  session.draws key1 ready1.pool.pid b session.DRAW_SCORE fresh
                let v := alloc.vec.Vec.with_capacity Std.I64 self.z.attempts
                let scores ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
                    v
                let i ← 2#usize * self.z.attempts
                let out := alloc.vec.Vec.with_capacity Std.U8 i
                let (r8, v1) ←
                  ahead.blocks.Pool.score_loop
                    { start := 0#usize, «end» := self.z.attempts }
                    ready1.pool.blocks b drawn.fixed drawn.salts drawn.void
                    drawn.latents drawn.nonces drawn.sums drawn.sd drawn.cm
                    bound.ct g.d val1 draw picks scores (alloc.vec.Vec.new
                    Std.U16) out
                ok (r8,
                  {
                    self
                      with
                      stage :=
                        (ahead.pool.Stage.Ready
                          {
                            ready1
                              with
                              pool := { ready1.pool with blocks := v1 }
                          })
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r8, { self with stage := (ahead.pool.Stage.Ready ready1) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r7, { self with stage := (ahead.pool.Stage.Ready ready1) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r6, { self with stage := (ahead.pool.Stage.Ready ready1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r4, { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::prove]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.prove
  (self : ahead.pool.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | ahead.blocks.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored drawn scored =>
        let s ← b / self.z.blocks
        let (s1, ready2) ← ahead.blocks.spend ready1 self.z s
        match s1 with
        | ahead.blocks.Series.Open early own =>
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let party ← key.Key.party key1
          let p ← session.parts key1
          let l ← ahead.Sizes.layout self.z
          let (r3, r4) ← session.attempt r2 l
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r5, r6) ← session.scores r4 self.z.signers
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let r7 ← pingo.wire.Reader.done r6
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (o, _) ← alloc.vec.Vec.swap_remove Global scored.picks val1
                let r8 ← core.option.Option.ok_or o pingo.Abort.Refused
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let sent ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) scored.sent val1
                  let i ← b * self.z.attempts
                  let i1 ← i + val1
                  let coin ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) ready2.pool.coins.masked i1
                  let i2 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) val2 key1.place
                  if i2 != sent
                  then
                    ok (core.result.Result.Err pingo.Abort.Refused,
                      { self with stage := (ahead.pool.Stage.Ready ready2) })
                  else
                    let s2 := alloc.vec.Vec.deref val2
                    let b1 ← pingo.names.passes g.d coin s2
                    if b1
                    then
                      let twist ← pingo.latent.twist ready2.tr b val1 party
                      let bits ←
                        ahead.values.Held.bits ready2.pool.held p s false
                      let fixed ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice
                          pingo.latent.Fixed) drawn.fixed val1
                      let latent ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice
                          glaze.latent.Latent) drawn.latents val1
                      let v ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (Array.Insts.ZeroizeZeroize 13#usize
                          (zeroize.Zeroize.Blanket
                          U16.Insts.ZeroizeDefaultIsZeroes))) drawn.sums
                      let sums ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
                          13#usize)) v val1
                      let i3 ← pingo.seeds.mask_of sums
                      let i4 ← pingo.seeds.mask_of bits.own
                      let chi ← lift (i3 ^^^ i4)
                      let hash := Array.repeat 48#usize 0#u8
                      let (s3, to_slice_mut_back) ←
                        lift (Array.to_slice_mut hash)
                      let s4 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.U8)) val3.c_tilde { «end» := pingo.names.HASH }
                      let s5 ←
                        core.slice.Slice.copy_from_slice core.marker.CopyU8 s3
                          s4
                      let hash1 := to_slice_mut_back s5
                      let «name» ←
                        ahead.statement ready2.pool.pid
                          {
                            b,
                            k := val1,
                            ct := scored.ct,
                            hash := hash1,
                            c := val3.c,
                            scores := val2
                          } party s chi
                      let matrix ← pingo.latent.Twist.matrix twist
                      let s6 := alloc.vec.Vec.deref «name»
                      let s7 := alloc.vec.Vec.deref matrix
                      let r9 ← session.turn_of key1 0#usize
                      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                      match cf5 with
                      | core.ops.control_flow.ControlFlow.Continue val4 =>
                        let a ← key.Turn.kappa_half val4
                        let kappa ←
                          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize
                            128#usize (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) a
                        let i5 ← pingo.latent.radius latent
                        let a1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (Array.Insts.ZeroizeZeroize 128#usize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) kappa
                        let v1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) scored.scores
                        let i6 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.I64) v1
                            val1
                        let (entries, holds) ←
                          pingo.relation.entries g.d
                            {
                              «name» := s6,
                              c := val3.c,
                              rotation := s7,
                              shift := twist.shift,
                              sent
                            }
                            {
                              a := fixed.a,
                              u := fixed.u,
                              shell := latent.shell,
                              radius := i5,
                              kappa := a1,
                              score := i6,
                              sums
                            }
                        let entries1 ←
                          zeroize.Zeroizing.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I128.Insts.ZeroizeDefaultIsZeroes)) entries
                        if holds
                        then
                          let (v2, deref_mut_back) ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              I128.Insts.ZeroizeDefaultIsZeroes)) entries1
                          let (s8, deref_mut_back1) ←
                            lift (alloc.vec.Vec.deref_mut v2)
                          let s9 ← ahead.blocks.halves bits.own s8
                          let i7 ← ahead.Sizes.folds self.z
                          let late ←
                            ahead.values.late_known p ready2.pool.pid s i7
                          let (k, v3) := early
                          let v4 := deref_mut_back1 s9
                          let entries2 := deref_mut_back v4
                          let v5 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              I128.Insts.ZeroizeDefaultIsZeroes)) entries2
                          let s10 := alloc.vec.Vec.deref v5
                          let masked ← session.masked_all fixed k s10 late
                          let v6 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              I128.Insts.ZeroizeDefaultIsZeroes)) masked
                          let s11 := alloc.vec.Vec.deref v6
                          let a2 ← pingo.params.SIZES
                          let s12 ← lift (Array.to_slice a2)
                          let b2 ← pingo.wire.masked_fit s11 s12 g.d.extra
                          let b3 ← ct.open core.core.marker.CopyBool b2
                          if b3
                          then
                            let v7 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) masked
                            let s13 := alloc.vec.Vec.deref v7
                            ct.open_slice core.marker.CopyI128 s13
                            let s14 := alloc.vec.Vec.deref «name»
                            ct.open_slice core.marker.CopyU8 s14
                            let chi1 ← ct.open core.marker.CopyU16 chi
                            let v8 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) masked
                            let s15 := alloc.vec.Vec.deref v8
                            let first ←
                              ahead.fold.first
                                {
                                  «name» := s6,
                                  c := val3.c,
                                  rotation := s7,
                                  shift := twist.shift,
                                  sent
                                } s15
                            let a3 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (Array.Insts.ZeroizeZeroize 128#usize
                                (zeroize.Zeroize.Blanket
                                I64.Insts.ZeroizeDefaultIsZeroes)) kappa
                            let lifted ← ahead.blocks.lifted a3 bits.own
                            let v9 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) entries2
                            let s16 := alloc.vec.Vec.deref v9
                            let v10 ← pingo.relation.lift s16
                            let x ←
                              zeroize.Zeroizing.new
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                pingo.field.Fe.Insts.ZeroizeZeroize) v10
                            let i8 ← ahead.Sizes.folds self.z
                            let last ← i8 - 1#usize
                            let v11 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                pingo.field.Fe.Insts.ZeroizeZeroize) lifted
                            let left ←
                              alloc.vec.Vec.index
                                (core.slice.index.SliceIndexRangeToUsizeSlice
                                pingo.field.Fe) v11
                                { «end» := pingo.params.KAPPA }
                            let v12 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                pingo.field.Fe.Insts.ZeroizeZeroize) lifted
                            let right ←
                              alloc.vec.Vec.index
                                (core.slice.index.SliceIndexRangeFromUsizeSlice
                                pingo.field.Fe) v12
                                { start := pingo.params.KAPPA }
                            let (a4, v13) := first
                            let s17 := alloc.vec.Vec.deref v13
                            let v14 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                pingo.field.Fe.Insts.ZeroizeZeroize) x
                            let s18 := alloc.vec.Vec.deref v14
                            let f ←
                              alloc.vec.Vec.index
                                (core.slice.index.SliceIndexUsizeSlice
                                pingo.field.Fe) late.fields last
                            let claim ←
                              ahead.fold.claim g.d
                                {
                                  «name» := s6,
                                  c := val3.c,
                                  rotation := s7,
                                  shift := twist.shift,
                                  sent
                                } s17 chi1 s18 left right f
                            let b4 ←
                              ahead.values.Held.impl.basis ready2.pool.held
                            let s19 := alloc.vec.Vec.deref late.fields
                            let (folding, rest) ←
                              ahead.blocks.folded self.z b4 claim a4 s19
                            let i9 ← ahead.Sizes.proof self.z g.d
                            let proof := alloc.vec.Vec.with_capacity Std.U8 i9
                            let v15 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (Array.Insts.ZeroizeZeroize 32#usize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes))) drawn.salts
                            let a5 ←
                              alloc.vec.Vec.index
                                (core.slice.index.SliceIndexUsizeSlice (Array
                                Std.U8 32#usize)) v15 val1
                            let s20 ← lift (Array.to_slice a5)
                            let proof1 ←
                              alloc.vec.Vec.extend_from_slice
                                core.clone.CloneU8 proof s20
                            let s21 := alloc.vec.Vec.deref v3
                            let i10 ← b % self.z.blocks
                            let i11 ← i10 * self.z.attempts
                            let i12 ← i11 + val1
                            let v16 ← pingo.tree.path s21 i12
                            let s22 := alloc.vec.Vec.deref v16
                            let proof2 ← ahead.blocks.add_path s22 proof1
                            let v17 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) masked
                            let s23 := alloc.vec.Vec.deref v17
                            let a6 ← pingo.params.SIZES
                            let s24 ← lift (Array.to_slice a6)
                            let proof3 ←
                              pingo.wire.pack_masked s23 s24 g.d.extra proof2
                            let a7 ← lift (core.num.U16.to_le_bytes chi1)
                            let s25 ← lift (Array.to_slice a7)
                            let proof4 ←
                              alloc.vec.Vec.extend_from_slice
                                core.clone.CloneU8 proof3 s25
                            let s26 := alloc.vec.Vec.deref folding
                            let v18 ← ahead.values.write s26
                            let s27 := alloc.vec.Vec.deref v18
                            let proof5 ←
                              alloc.vec.Vec.extend_from_slice
                                core.clone.CloneU8 proof4 s27
                            let s28 := alloc.vec.Vec.deref proof5
                            ct.open_slice core.marker.CopyU8 s28
                            let (nonce1, _) ←
                              alloc.vec.Vec.swap_remove Global drawn.nonces
                                val1
                            let v19 ←
                              alloc.vec.CloneVec.clone core.clone.CloneU8
                                proof5
                            let (_, index_mut_back) ←
                              alloc.vec.Vec.index_mut
                                (core.slice.index.SliceIndexUsizeSlice
                                ahead.blocks.Block) ready2.pool.blocks b
                            let v20 :=
                              index_mut_back (ahead.blocks.Block.Proved
                                {
                                  ct := scored.ct,
                                  k := val1,
                                  hash := hash1,
                                  sent,
                                  proof := v19,
                                  twist := (twist.shift, matrix),
                                  nonce := nonce1,
                                  own,
                                  rest
                                })
                            ok (core.result.Result.Ok proof5,
                              {
                                self
                                  with
                                  stage :=
                                    (ahead.pool.Stage.Ready
                                      {
                                        ready2
                                          with
                                          pool :=
                                            { ready2.pool with blocks := v20 }
                                      })
                              })
                          else
                            ok (core.result.Result.Err pingo.Abort.Own,
                              {
                                self
                                  with
                                  stage := (ahead.pool.Stage.Ready ready2)
                              })
                        else
                          ok (core.result.Result.Err pingo.Abort.Own,
                            {
                              self
                                with
                                stage := (ahead.pool.Stage.Ready ready2)
                            })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r10 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            pingo.Abort) residual
                        ok (r10,
                          { self with stage := (ahead.pool.Stage.Ready ready2)
                          })
                    else
                      ok (core.result.Result.Err pingo.Abort.Refused,
                        { self with stage := (ahead.pool.Stage.Ready ready2) })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r9 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      pingo.Abort) residual
                  ok (r9,
                    { self with stage := (ahead.pool.Stage.Ready ready2) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r8, { self with stage := (ahead.pool.Stage.Ready ready2) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r7, { self with stage := (ahead.pool.Stage.Ready ready2) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r5, { self with stage := (ahead.pool.Stage.Ready ready2) })
        | ahead.blocks.Series.Spent =>
          ok (core.result.Result.Err pingo.Abort.Refused,
            { self with stage := (ahead.pool.Stage.Ready ready2) })
      | ahead.blocks.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::listed]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.listed_loop.body
  (place : Std.Usize) (own : Slice Std.U8) (r : pingo.wire.Reader)
  (len : Std.Usize) (others : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, out))
  | some a =>
    let «at» ←
      if a < place
      then ok a
      else ok (core.num.Usize.saturating_sub a 1#usize)
    if a = place
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 own
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))
    else
      let i ← len * «at»
      let i1 ← «at» + 1#usize
      let i2 ← len * i1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) others
          { start := i, «end» := i2 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))

/-- [glaze_helped::ahead::blocks::listed]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.listed_loop
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize)
  (own : Slice Std.U8) (r : pingo.wire.Reader) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (others : Slice Std.U8) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => ahead.blocks.listed_loop.body place own r len others
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::blocks::listed]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.listed
  (z : ahead.Sizes) (place : Std.Usize) (own : Slice Std.U8)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × pingo.wire.Reader)
  := do
  let len := Slice.len own
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) z.signers
  let i ← z.signers - 1#usize
  let i1 ← len * i
  let (r1, r2) ← pingo.wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, i2, out1) ←
      ahead.blocks.listed_loop { start := 0#usize, «end» := z.signers } place
        own r2 len out val
    ok (core.result.Result.Ok out1, { b := s, «at» := i2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::ahead::blocks::tested]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.tested
  (key1 : key.Key) (z : ahead.Sizes) (ready : ahead.pool.Ready)
  (seen : ahead.blocks.Seen) (a : Std.Usize) (bytes : Slice Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × ahead.blocks.Seen)
  := do
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.active a
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let r ← ahead.read_proof g.d z bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice (Array.make 2#usize [ seen.call.b, party ]))
    let v ← pingo.names.input ready.pool.pid s
    let s1 := alloc.vec.Vec.deref v
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I128) val.masked { «end» := pingo.params.LEAF }
    let leaf ← pingo.names.leaf s1 seen.call.k val.salt s2
    let s3 ← seen.call.b / z.blocks
    let i ← seen.call.b % z.blocks
    let i1 ← i * z.attempts
    let «at» ← i1 + seen.call.k
    let s4 ← lift (Array.to_slice (Array.make 2#usize [ s3, party ]))
    let v1 ← pingo.names.input ready.pool.pid s4
    let s5 := alloc.vec.Vec.deref v1
    let s6 := alloc.vec.Vec.deref val.path
    let a1 ← pingo.tree.root s5 leaf «at» s6
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 64#usize))) ready.roots a
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v2 s3
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 a2
    if b
    then ok (core.result.Result.Err pingo.Abort.Test, seen)
    else
      let v3 ← alloc.vec.Vec.push seen.proofs val
      if a = key1.place
      then ok (core.result.Result.Ok (), { seen with proofs := v3 })
      else
        let t ← pingo.latent.twist ready.tr seen.call.b seen.call.k party
        let bad ← pingo.latent.Twist.void t
        if bad
        then
          ok (core.result.Result.Err pingo.Abort.Test,
            { seen with proofs := v3 })
        else ok (core.result.Result.Ok (), { seen with proofs := v3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, seen)

/-- [glaze_helped::ahead::blocks::twists]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.twists_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (tr : Array Std.U8 64#usize)
  (call : ahead.Call) (iter : core.ops.range.Range Std.Usize)
  (own : ahead.blocks.Proved)
  (out : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.blocks.Proved ×
    (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32)))) ((alloc.vec.Vec
    (Std.U64 × (alloc.vec.Vec Std.I32))) × ahead.blocks.Proved))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, own))
  | some a =>
    if a = i
    then
      let (p, p1) ←
        core.mem.take (Pair.Insts.CoreDefaultDefault core.default.DefaultU64
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I32)) own.twist
      let out1 ← alloc.vec.Vec.push out p
      ok (cont (iter1, { own with twist := p1 }, out1))
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          a
      let twist ← pingo.latent.twist tr call.b call.k i1
      let v1 ← pingo.latent.Twist.matrix twist
      let out1 ← alloc.vec.Vec.push out (twist.shift, v1)
      ok (cont (iter1, own, out1))

/-- [glaze_helped::ahead::blocks::twists]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.twists_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (tr : Array Std.U8 64#usize) (call : ahead.Call)
  (own : ahead.blocks.Proved)
  (out : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32))) :
  Result ((alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32))) ×
    ahead.blocks.Proved)
  := do
  loop
    (fun (iter1, own1, out1) => ahead.blocks.twists_loop.body v i tr call iter1
      own1 out1)
    (iter, own, out)

/-- [glaze_helped::ahead::blocks::twists]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.twists
  (key1 : key.Key) (tr : Array Std.U8 64#usize) (call : ahead.Call)
  (own : ahead.blocks.Proved) :
  Result ((alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32))) ×
    ahead.blocks.Proved)
  := do
  let i := alloc.vec.Vec.len key1.active
  let out := alloc.vec.Vec.with_capacity (Std.U64 × (alloc.vec.Vec Std.I32)) i
  let i1 := alloc.vec.Vec.len key1.active
  ahead.blocks.twists_loop { start := 0#usize, «end» := i1 } key1.active
    key1.place tr call own out

/-- [glaze_helped::ahead::blocks::test_all]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.test_all_loop.body
  (key1 : key.Key) (z : ahead.Sizes) (ready : ahead.pool.Ready)
  (all : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (seen : ahead.blocks.Seen) (out : core.result.Result Unit pingo.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.blocks.Seen ×
    (core.result.Result Unit pingo.Abort)) ((core.result.Result Unit
    pingo.Abort) × ahead.blocks.Seen))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, seen))
  | some a =>
    let b ← core.result.Result.is_ok out
    if b
    then
      let v ← Slice.index_usize all a
      let s := alloc.vec.Vec.deref v
      let (out1, seen1) ← ahead.blocks.tested key1 z ready seen a s
      ok (cont (iter1, seen1, out1))
    else ok (cont (iter1, seen, out))

/-- [glaze_helped::ahead::blocks::test_all]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.test_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key) (z : ahead.Sizes)
  (ready : ahead.pool.Ready) (seen : ahead.blocks.Seen)
  (all : Slice (alloc.vec.Vec Std.U8))
  (out : core.result.Result Unit pingo.Abort) :
  Result ((core.result.Result Unit pingo.Abort) × ahead.blocks.Seen)
  := do
  loop
    (fun (iter1, seen1, out1) => ahead.blocks.test_all_loop.body key1 z ready
      all iter1 seen1 out1)
    (iter, seen, out)

/-- [glaze_helped::ahead::blocks::test_all]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.test_all
  (key1 : key.Key) (z : ahead.Sizes) (ready : ahead.pool.Ready)
  (seen : ahead.blocks.Seen) (all : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × ahead.blocks.Seen)
  := do
  let i := Slice.len all
  ahead.blocks.test_all_loop { start := 0#usize, «end» := i } key1 z ready seen
    all (core.result.Result.Ok ())

/-- [glaze_helped::ahead::blocks::called]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.called
  (key1 : key.Key) (z : ahead.Sizes) (ready : ahead.pool.Ready) (b : Std.Usize)
  (own : ahead.blocks.Proved) (r : pingo.wire.Reader) :
  Result ((core.result.Result (ahead.blocks.Seen × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) pingo.Abort) × pingo.wire.Reader)
  := do
  let l ← ahead.Sizes.layout z
  let (r1, r2) ← session.attempt r l
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pingo.wire.Reader.array 48#usize r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← session.scores r4 z.signers
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref own.proof
        let (r7, r8) ← ahead.blocks.listed z key1.place s r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r9 ← pingo.wire.Reader.done r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i ← b * z.attempts
            let i1 ← i + val
            let coin ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U16) ready.pool.coins.masked i1
            if val != own.k
            then ok (core.result.Result.Err pingo.Abort.Refused, r8)
            else
              let s1 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) val1 ()
              let s2 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) 
                  own.hash ()
              let b1 ←
                core.cmp.PartialEq.ne.trait_default
                  (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s1
                  s2
              if b1
              then ok (core.result.Result.Err pingo.Abort.Refused, r8)
              else
                let i2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.U16) val2 key1.place
                if i2 != own.sent
                then ok (core.result.Result.Err pingo.Abort.Refused, r8)
                else
                  let g ←
                    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                      key1.group
                  let s3 := alloc.vec.Vec.deref val2
                  let b2 ← pingo.names.passes g.d coin s3
                  if b2
                  then
                    let s4 ← lift (Array.to_slice val1)
                    let (_, a) ← pingo.names.challenge s4
                    let a1 := Array.repeat 64#usize 0#u8
                    let s5 := alloc.vec.Vec.deref val3
                    let (r10, seen) ←
                      ahead.blocks.test_all key1 z ready
                        {
                          call :=
                            {
                              b,
                              k := val,
                              ct := own.ct,
                              hash := val1,
                              c := a,
                              scores := val2
                            },
                          proofs := (alloc.vec.Vec.new ahead.Proof),
                          first := a1,
                          coin := pingo.field.Fe.ZERO,
                          second := (alloc.vec.Vec.new Std.U8)
                        } s5
                    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
                    match cf5 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      ok (core.result.Result.Ok (seen, val3), r8)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r11 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (ahead.blocks.Seen × (alloc.vec.Vec (alloc.vec.Vec
                          Std.U8))) (core.convert.FromSame pingo.Abort)
                          residual
                      ok (r11, r8)
                  else ok (core.result.Result.Err pingo.Abort.Refused, r8)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r10 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (ahead.blocks.Seen × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
                (core.convert.FromSame pingo.Abort) residual
            ok (r10, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (ahead.blocks.Seen × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
              (core.convert.FromSame pingo.Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (ahead.blocks.Seen × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame pingo.Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (ahead.blocks.Seen × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame pingo.Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (ahead.blocks.Seen × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::ahead::blocks::seconds]: loop body 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.blocks.seconds_loop.body
  (all : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec pingo.field.Fe)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec
    pingo.field.Fe)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some a =>
    let v ← Slice.index_usize all a
    let s := alloc.vec.Vec.deref v
    let r ← ahead.values.read s ahead.fold.SECOND
    match r with
    | core.result.Result.Ok v1 =>
      let out1 ← alloc.vec.Vec.push out v1
      ok (cont (iter1, out1, fine))
    | core.result.Result.Err _ => ok (cont (iter1, out, false))

/-- [glaze_helped::ahead::blocks::seconds]: loop 0:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.blocks.seconds_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)) (fine : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => ahead.blocks.seconds_loop.body all iter1 out1
      fine1)
    (iter, out, fine)

/-- [glaze_helped::ahead::blocks::seconds]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.seconds
  (all : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
    pingo.Abort)
  := do
  let i := Slice.len all
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec pingo.field.Fe) i
  let i1 := Slice.len all
  let (out1, fine) ←
    ahead.blocks.seconds_loop { start := 0#usize, «end» := i1 } all out true
  if fine
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err pingo.Abort.Malformed)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::coin]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.coin
  (self : ahead.pool.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | ahead.blocks.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Proved own =>
        if self.z.coin
        then
          let (r3, _) ← ahead.blocks.called key1 self.z ready1 b own r2
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (seen, all) := val1
            let i ← 4#usize + pingo.names.HASH
            let i1 ← 2#usize * self.z.signers
            let i2 ← i + i1
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                { start := 2#usize, «end» := i2 }
            let s1 := alloc.vec.Vec.deref all
            let a ← ahead.first_view own.ct s s1
            let p ← session.parts key1
            let i3 ← b / self.z.blocks
            let point ← ahead.values.coin p ready1.pool.pid i3
            let (f, _) ← ahead.blocks.among self.z key1.place
            let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f point
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array
                pingo.field.Fe 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let part ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) ret
            let v ← ahead.blocks.staged a 2#u8
            let s2 := alloc.vec.Vec.deref v
            let (v1, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) part
            let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
            let s4 ← ahead.values.pad p self.z.signers ahead.blocks.PAD s2 s3
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                ahead.blocks.Block) ready1.pool.blocks b
            let v2 := deref_mut_back1 s4
            let part1 := deref_mut_back v2
            let v3 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) part1
            let s5 := alloc.vec.Vec.deref v3
            let v4 ← ahead.values.write s5
            let v5 :=
              index_mut_back (ahead.blocks.Block.Coined own
                { seen with first := a })
            ok (core.result.Result.Ok v4,
              {
                self
                  with
                  stage :=
                    (ahead.pool.Stage.Ready
                      { ready1 with pool := { ready1.pool with blocks := v5 } })
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r4, { self with stage := (ahead.pool.Stage.Ready ready1) })
        else
          ok (core.result.Result.Err pingo.Abort.Refused,
            { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::second]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.second
  (self : ahead.pool.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | ahead.blocks.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined own seen =>
        let (r3, r4) ← pingo.wire.Reader.field r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r5 ← pingo.wire.Reader.done r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (o, o1) := core.option.Option.take own.rest
            match o with
            | none =>
              ok (core.result.Result.Err pingo.Abort.Refused,
                { self with stage := (ahead.pool.Stage.Ready ready1) })
            | some rest =>
              let k ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
              let i ← key.Key.party k
              let h ← ahead.fold.start seen.first val1 i
              let b1 ← ahead.values.Held.impl.basis ready1.pool.held
              let (c, z) := rest
              let v ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) z
              let s := alloc.vec.Vec.deref v
              let v1 ← ahead.fold.Basis.second b1 c val1 h s
              let s1 := alloc.vec.Vec.deref v1
              let v2 ← ahead.values.write s1
              let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 v2
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  ahead.blocks.Block) ready1.pool.blocks b
              let v3 :=
                index_mut_back (ahead.blocks.Block.Folded
                  { own with rest := o1 }
                  { seen with coin := val1, second := v2 })
              ok (core.result.Result.Ok out,
                {
                  self
                    with
                    stage :=
                      (ahead.pool.Stage.Ready
                        { ready1 with pool := { ready1.pool with blocks := v3 }
                        })
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r6, { self with stage := (ahead.pool.Stage.Ready ready1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r5, { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::open]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.open
  (self : ahead.pool.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | ahead.blocks.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Proved own =>
        if self.z.coin
        then
          ok (core.result.Result.Err pingo.Abort.Refused,
            { self with stage := (ahead.pool.Stage.Ready ready1) })
        else
          let (r3, _) ← ahead.blocks.called key1 self.z ready1 b own r2
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (seen, all) := val1
            let i ← 4#usize + pingo.names.HASH
            let i1 ← 2#usize * self.z.signers
            let i2 ← i + i1
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                { start := 2#usize, «end» := i2 }
            let s1 := alloc.vec.Vec.deref all
            let view ← pingo.names.view own.ct s s1
            let (vw, weights) := view
            let s2 ← b / self.z.blocks
            let p ← session.parts key1
            let (o, o1) := core.option.Option.take own.own
            let values ←
              match o with
              | none => ahead.blocks.own_values key1 ready1 s2
              | some values1 => ok values1
            let s3 := alloc.vec.Vec.deref key1.active
            let s4 := alloc.vec.Vec.deref seen.proofs
            let (v, own1) ←
              ahead.blocks.twists key1 ready1.tr seen.call
                { own with own := o1 }
            let s5 := alloc.vec.Vec.deref v
            let s6 := alloc.vec.Vec.deref weights
            let s7 :=
              alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec
                pingo.field.Fe))
            let (weight, small) ← ahead.blocks.among self.z key1.place
            let g ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
            let b1 ← ahead.values.Held.impl.basis ready1.pool.held
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) values.prime
            let s8 := alloc.vec.Vec.deref v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) ready1.kappa
            let s9 := alloc.vec.Vec.deref v2
            let v3 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) ready1.one
            let f ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                pingo.field.Fe) v3 0#usize
            let check ←
              ahead.View.apply
                {
                  pid := ready1.pool.pid,
                  call := seen.call,
                  series := s2,
                  parties := s3,
                  proofs := s4,
                  twists := s5,
                  weights := s6,
                  first := seen.first,
                  coin := seen.coin,
                  second := s7
                } g.d self.z b1 s8 s9 f
            let v4 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) values.screens.prime
            let f1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                pingo.field.Fe) v4 0#usize
            let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f1
            let f3 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub check f2
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f3 ] : Array
                pingo.field.Fe 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let prime ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) ret
            let s10 := alloc.vec.Vec.deref weights
            let (v5, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) prime
            let (s11, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
            let s12 ←
              ahead.blocks.add_gap self.z ready1.pool.held s2 seen.coin s10
                weight s11
            let i3 ← seen.call.k + 1#usize
            let y1 ← ahead.values.Held.of_block ready1.pool.held p b i3
            let v6 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) y1
            let b2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ahead.binary.Big) v6 seen.call.k
            let v7 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) values.binary
            let b3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ahead.binary.Big) v7 0#usize
            let b4 ← ahead.binary.Big.plus b2 b3
            let s13 := alloc.vec.Vec.deref seen.proofs
            let b5 ← ahead.all_chi s13
            let v8 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) ready1.twin
            let b6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ahead.binary.Big) v8 0#usize
            let b7 ← ahead.binary.Big.times b5 b6
            let bits ← ahead.binary.Big.plus b4 b7
            let v9 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) values.screens.binary
            let b8 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ahead.binary.Big) v9 0#usize
            let b9 ← ahead.binary.Big.scale b8 small
            let b10 ← ahead.binary.Big.plus bits b9
            let y2 ←
              lift (Std.Array.to_slice (Array.make 1#usize [ b10 ] : Array
                ahead.binary.Big 1#usize))
            let ret1 := alloc.slice.Slice.into_vec y2
            let twin ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) ret1
            let v10 ← ahead.blocks.staged vw 0#u8
            let s14 := alloc.vec.Vec.deref v10
            let v11 := deref_mut_back1 s12
            let prime1 := deref_mut_back v11
            let (v12, deref_mut_back2) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) prime1
            let (s15, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v12)
            let s16 ←
              ahead.values.pad p self.z.signers ahead.blocks.PAD s14 s15
            let v13 ← ahead.blocks.staged vw 0#u8
            let s17 := alloc.vec.Vec.deref v13
            let (v14, deref_mut_back4) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) twin
            let (s18, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v14)
            let s19 ←
              ahead.values.pad_big p self.z.signers ahead.blocks.TWIN s17 s18
            let v15 := deref_mut_back3 s16
            let prime2 := deref_mut_back2 v15
            let v16 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                pingo.field.Fe.Insts.ZeroizeZeroize) prime2
            let s20 := alloc.vec.Vec.deref v16
            let out ← ahead.values.write s20
            let v17 := deref_mut_back5 s19
            let twin1 := deref_mut_back4 v17
            let v18 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                ahead.binary.Big.Insts.ZeroizeZeroize) twin1
            let s21 := alloc.vec.Vec.deref v18
            let out1 ← ahead.pool.write_big s21 out
            let (v19, _) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                256#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) own1.nonce
            let (v20, _) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                Std.U32 256#usize)) v19
            let nonce1 ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) v20
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                ahead.blocks.Block) ready1.pool.blocks b
            let v21 :=
              index_mut_back (ahead.blocks.Block.Opened
                { vw, hash := own1.hash, nonce := nonce1, own := values })
            ok (core.result.Result.Ok out1,
              {
                self
                  with
                  stage :=
                    (ahead.pool.Stage.Ready
                      { ready1 with pool := { ready1.pool with blocks := v21 }
                      })
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r4, { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded own seen =>
        let s := alloc.vec.Vec.deref seen.second
        let (r3, r4) ← ahead.blocks.listed self.z key1.place s r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r5 ← pingo.wire.Reader.done r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s1 := alloc.vec.Vec.deref val1
            let view ← ahead.second_view seen.first seen.coin s1
            let s2 := alloc.vec.Vec.deref val1
            let r6 ← ahead.blocks.seconds s2
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (vw, weights) := view
              let s3 ← b / self.z.blocks
              let p ← session.parts key1
              let (o, o1) := core.option.Option.take own.own
              let values ←
                match o with
                | none => ahead.blocks.own_values key1 ready1 s3
                | some values1 => ok values1
              let s4 := alloc.vec.Vec.deref key1.active
              let s5 := alloc.vec.Vec.deref seen.proofs
              let (v, own1) ←
                ahead.blocks.twists key1 ready1.tr seen.call
                  { own with own := o1 }
              let s6 := alloc.vec.Vec.deref v
              let s7 := alloc.vec.Vec.deref weights
              let s8 := alloc.vec.Vec.deref val2
              let (weight, small) ← ahead.blocks.among self.z key1.place
              let g ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
              let b1 ← ahead.values.Held.impl.basis ready1.pool.held
              let v1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) values.prime
              let s9 := alloc.vec.Vec.deref v1
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) ready1.kappa
              let s10 := alloc.vec.Vec.deref v2
              let v3 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) ready1.one
              let f ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  pingo.field.Fe) v3 0#usize
              let check ←
                ahead.View.apply
                  {
                    pid := ready1.pool.pid,
                    call := seen.call,
                    series := s3,
                    parties := s4,
                    proofs := s5,
                    twists := s6,
                    weights := s7,
                    first := seen.first,
                    coin := seen.coin,
                    second := s8
                  } g.d self.z b1 s9 s10 f
              let v4 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) values.screens.prime
              let f1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  pingo.field.Fe) v4 0#usize
              let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f1
              let f3 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub check f2
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ f3 ] : Array
                  pingo.field.Fe 1#usize))
              let ret := alloc.slice.Slice.into_vec y
              let prime ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) ret
              let s11 := alloc.vec.Vec.deref weights
              let (v5, deref_mut_back) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime
              let (s12, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
              let s13 ←
                ahead.blocks.add_gap self.z ready1.pool.held s3 seen.coin s11
                  weight s12
              let i ← seen.call.k + 1#usize
              let y1 ← ahead.values.Held.of_block ready1.pool.held p b i
              let v6 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) y1
              let b2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) v6 seen.call.k
              let v7 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) values.binary
              let b3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) v7 0#usize
              let b4 ← ahead.binary.Big.plus b2 b3
              let s14 := alloc.vec.Vec.deref seen.proofs
              let b5 ← ahead.all_chi s14
              let v8 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) ready1.twin
              let b6 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) v8 0#usize
              let b7 ← ahead.binary.Big.times b5 b6
              let bits ← ahead.binary.Big.plus b4 b7
              let v9 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) values.screens.binary
              let b8 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) v9 0#usize
              let b9 ← ahead.binary.Big.scale b8 small
              let b10 ← ahead.binary.Big.plus bits b9
              let y2 ←
                lift (Std.Array.to_slice (Array.make 1#usize [ b10 ] : Array
                  ahead.binary.Big 1#usize))
              let ret1 := alloc.slice.Slice.into_vec y2
              let twin ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) ret1
              let v10 ← ahead.blocks.staged vw 0#u8
              let s15 := alloc.vec.Vec.deref v10
              let v11 := deref_mut_back1 s13
              let prime1 := deref_mut_back v11
              let (v12, deref_mut_back2) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime1
              let (s16, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v12)
              let s17 ←
                ahead.values.pad p self.z.signers ahead.blocks.PAD s15 s16
              let v13 ← ahead.blocks.staged vw 0#u8
              let s18 := alloc.vec.Vec.deref v13
              let (v14, deref_mut_back4) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) twin
              let (s19, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v14)
              let s20 ←
                ahead.values.pad_big p self.z.signers ahead.blocks.TWIN s18 s19
              let v15 := deref_mut_back3 s17
              let prime2 := deref_mut_back2 v15
              let v16 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime2
              let s21 := alloc.vec.Vec.deref v16
              let out ← ahead.values.write s21
              let v17 := deref_mut_back5 s20
              let twin1 := deref_mut_back4 v17
              let v18 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) twin1
              let s22 := alloc.vec.Vec.deref v18
              let out1 ← ahead.pool.write_big s22 out
              let (v19, _) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 256#usize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
                  own1.nonce
              let (v20, _) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                  Std.U32 256#usize)) v19
              let nonce1 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 256#usize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
                  v20
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  ahead.blocks.Block) ready1.pool.blocks b
              let v21 :=
                index_mut_back (ahead.blocks.Block.Opened
                  { vw, hash := own1.hash, nonce := nonce1, own := values })
              ok (core.result.Result.Ok out1,
                {
                  self
                    with
                    stage :=
                      (ahead.pool.Stage.Ready
                        {
                          ready1
                            with
                            pool := { ready1.pool with blocks := v21 }
                        })
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r7, { self with stage := (ahead.pool.Stage.Ready ready1) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r6, { self with stage := (ahead.pool.Stage.Ready ready1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r5, { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::ahead::blocks::{glaze_helped::ahead::pool::Pool}::answer]:
    Source: 'glaze/helped/src/ahead/blocks.rs' -/
def _root_.glaze_helped.ahead.blocks.Pool.answer
  (self : ahead.pool.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | ahead.pool.Stage.Ready ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, ready1, r2) ← ahead.blocks.take ready r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, b) := val
      match b with
      | ahead.blocks.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Committed _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Bound _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Scored _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Coined _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Folded _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Opened o =>
        let (r3, r4) ← pingo.wire.Reader.field r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← pingo.wire.Reader.take r4 32#usize
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let other ← ahead.binary.Big.decode val2
            let r7 ← pingo.wire.Reader.done r6
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  request { start := 2#usize }
              let vw ← ahead.last_view o.vw s
              let p ← session.parts key1
              let seed ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array Std.U8 32#usize)) key1.pairs key1.place
              let i ← key.Key.party key1
              let alone ← 1#u64 <<< i
              let s1 ← lift (Array.to_slice vw)
              let s2 ←
                pingo.stream.one (Rust.toStr "pingo/helped-key-p") seed alone s1
              let (xi, _) ← pingo.hash.field s2
              let s3 ← lift (Array.to_slice vw)
              let s4 ←
                pingo.stream.one (Rust.toStr "pingo/helped-key-l") seed alone s3
              let (b1, _) ← ahead.values.big s4
              let xi1 ←
                zeroize.Zeroizing.new (Pair.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) (xi, b1)
              let (prime, twin) ←
                ahead.blocks.toward self.z key1.place o.own val1 other
              let v ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime
              let f ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  pingo.field.Fe) v key1.place
              let (f1, _) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Pair.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) xi1
              let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
              let (v1, deref_mut_back) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  pingo.field.Fe) v1 key1.place
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) twin
              let b2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) v2 key1.place
              let (_, b3) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Pair.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) xi1
              let b4 ← ahead.binary.Big.plus b2 b3
              let (v3, deref_mut_back1) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) twin
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) v3 key1.place
              let v4 ← ahead.blocks.staged vw 1#u8
              let s5 := alloc.vec.Vec.deref v4
              let v5 := index_mut_back f2
              let prime1 := deref_mut_back v5
              let (v6, deref_mut_back2) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime1
              let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
              let s7 ← ahead.values.pad p self.z.signers ahead.blocks.PAD s5 s6
              let v7 ← ahead.blocks.staged vw 1#u8
              let s8 := alloc.vec.Vec.deref v7
              let v8 := index_mut_back1 b4
              let twin1 := deref_mut_back1 v8
              let (v9, deref_mut_back4) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) twin1
              let (s9, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v9)
              let s10 ←
                ahead.values.pad_big p self.z.signers ahead.blocks.TWIN s8 s9
              let i1 ← 64#usize * self.z.signers
              let i2 ← pingo.names.RESPONSE
              let i3 ← i1 + i2
              let out := alloc.vec.Vec.with_capacity Std.U8 i3
              let v10 := deref_mut_back3 s7
              let prime2 := deref_mut_back2 v10
              let v11 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  pingo.field.Fe.Insts.ZeroizeZeroize) prime2
              let s11 := alloc.vec.Vec.deref v11
              let v12 ← ahead.values.write s11
              let s12 := alloc.vec.Vec.deref v12
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s12
              let v13 := deref_mut_back5 s10
              let twin2 := deref_mut_back4 v13
              let v14 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  ahead.binary.Big.Insts.ZeroizeZeroize) twin2
              let s13 := alloc.vec.Vec.deref v14
              let out2 ← ahead.pool.write_big s13 out1
              let r8 ← session.turn_of key1 0#usize
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let s14 := alloc.vec.Vec.deref val3.share
                let v15 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 256#usize
                    (zeroize.Zeroize.Blanket
                    U32.Insts.ZeroizeDefaultIsZeroes))) o.nonce
                let s15 := alloc.vec.Vec.deref v15
                let response ← ahead.blocks.plain_response o.hash s14 s15
                let (v16, deref_mut_back6) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 256#usize
                    (zeroize.Zeroize.Blanket
                    U32.Insts.ZeroizeDefaultIsZeroes))) response
                let (s16, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v16)
                let s17 ← ahead.blocks.add_masks p self.z.signers vw s16
                let i4 ← key.Key.party key1
                let (f3, _) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Pair.Insts.ZeroizeZeroize
                    pingo.field.Fe.Insts.ZeroizeZeroize
                    ahead.binary.Big.Insts.ZeroizeZeroize) xi1
                let (_, b5) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Pair.Insts.ZeroizeZeroize
                    pingo.field.Fe.Insts.ZeroizeZeroize
                    ahead.binary.Big.Insts.ZeroizeZeroize) xi1
                let s18 ← ahead.lock vw i4 f3 b5
                let v17 := deref_mut_back7 s17
                let response1 := deref_mut_back6 v17
                let (v18, deref_mut_back8) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 256#usize
                    (zeroize.Zeroize.Blanket
                    U32.Insts.ZeroizeDefaultIsZeroes))) response1
                let (s19, deref_mut_back9) ← lift (alloc.vec.Vec.deref_mut v18)
                let (_, s20) ← pingo.names.shift s18 true s19
                let v19 := deref_mut_back9 s20
                let response2 := deref_mut_back8 v19
                let v20 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 256#usize
                    (zeroize.Zeroize.Blanket
                    U32.Insts.ZeroizeDefaultIsZeroes))) response2
                let s21 := alloc.vec.Vec.deref v20
                let out3 ← ahead.blocks.add_response s21 out2
                ok (core.result.Result.Ok out3,
                  { self with stage := (ahead.pool.Stage.Ready ready1) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r9, { self with stage := (ahead.pool.Stage.Ready ready1) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r8, { self with stage := (ahead.pool.Stage.Ready ready1) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r7, { self with stage := (ahead.pool.Stage.Ready ready1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r5, { self with stage := (ahead.pool.Stage.Ready ready1) })
      | ahead.blocks.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (ahead.pool.Stage.Ready ready1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (ahead.pool.Stage.Ready ready1) })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

end glaze_helped
