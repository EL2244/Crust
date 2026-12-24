-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealtCalls.Types
import Rust.PingoHelpedDealtCalls.Models
import Rust.Pingo.Models
import Rust.PingoHelpedDealtCalls.Funs.DealtSession
import Rust.PingoHelpedDealtCalls.Funs.KeyDealt
import Rust.Std.Extra.SwapRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Dealing]

/-- [glaze_helped::dealt::session::block::take]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.take_loop.body
  (v : alloc.vec.Vec dealt.session.block.Block) (r : pingo.wire.Reader)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec dealt.deal.Drafts))) ((alloc.vec.Vec (alloc.vec.Vec
    dealt.deal.Drafts)) × (Slice Std.U8) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, r.b, r.at))
  | some old =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        dealt.session.block.Block) v old
    match b with
    | dealt.session.block.Block.Rooted _ => ok (cont (iter1, v1))
    | dealt.session.block.Block.Committed _ _ => ok (cont (iter1, v1))
    | dealt.session.block.Block.Bound _ _ _ => ok (cont (iter1, v1))
    | dealt.session.block.Block.Scored _ _ _ _ => ok (cont (iter1, v1))
    | dealt.session.block.Block.Proved _ => ok (cont (iter1, v1))
    | dealt.session.block.Block.Used =>
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec dealt.deal.Drafts)) v1 old
      let v3 ← alloc.vec.Vec.clear Global v2
      let v4 := index_mut_back v3
      ok (cont (iter1, v4))

/-- [glaze_helped::dealt::session::block::take]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.take_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec dealt.session.block.Block)
  (v1 : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts))
  (r : pingo.wire.Reader) :
  Result ((alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)) × (Slice Std.U8) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, v2) => dealt.session.block.take_loop.body v r iter1 v2)
    (iter, v1)

/-- [glaze_helped::dealt::session::block::take]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.take
  (pool : dealt.session.Rooted) (r : pingo.wire.Reader) :
  Result ((core.result.Result (Std.Usize × dealt.session.block.Block)
    pingo.Abort) × dealt.session.Rooted × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len pool.blocks
    if val >= i
    then ok (core.result.Result.Err pingo.Abort.Refused, pool, r2)
    else
      let i1 := alloc.vec.Vec.len pool.blocks
      let (v, s, i2) ←
        dealt.session.block.take_loop { start := 0#usize, «end» := i1 }
          pool.blocks pool.ahead r2
      let (b, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          dealt.session.block.Block) pool.blocks val
      let (block, b1) := core.mem.replace b dealt.session.block.Block.Used
      let v1 := index_mut_back b1
      ok (core.result.Result.Ok (val, block),
        { pool with blocks := v1, ahead := v }, { b := s, «at» := i2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × dealt.session.block.Block) (core.convert.FromSame
        pingo.Abort) residual
    ok (r3, pool, r2)

/-- [glaze_helped::dealt::session::block::attempt_of]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.attempt_of
  (r : pingo.wire.Reader) (layout : pingo.engine.Layout) :
  Result ((core.result.Result Std.Usize pingo.Abort) × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val < layout.attempts
    then ok (core.result.Result.Ok val, r2)
    else ok (core.result.Result.Err pingo.Abort.Refused, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::dealt::session::block::scores]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.scores_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec Std.U16)) ((core.result.Result (alloc.vec.Vec Std.U16)
    pingo.Abort) × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← pingo.wire.Reader.score r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U16) (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2))

/-- [glaze_helped::dealt::session::block::scores]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.scores_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (out : alloc.vec.Vec Std.U16) :
  Result ((core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => dealt.session.block.scores_loop.body iter1 r1
      out1)
    (iter, r, out)

/-- [glaze_helped::dealt::session::block::scores]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.scores
  (r : pingo.wire.Reader) (t : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U16 t
  dealt.session.block.scores_loop { start := 0#usize, «end» := t } r out

/-- [glaze_helped::dealt::session::block::arrays]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.arrays_loop.body
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (out : alloc.vec.Vec (Array Std.U8 N)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec (Array Std.U8 N))) ((core.result.Result (alloc.vec.Vec
    (Array Std.U8 N)) pingo.Abort) × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← pingo.wire.Reader.array N r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array Std.U8 N)) (core.convert.FromSame pingo.Abort)
          residual
      ok (done (r3, r2))

/-- [glaze_helped::dealt::session::block::arrays]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.arrays_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (out : alloc.vec.Vec (Array Std.U8 N)) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 N)) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => dealt.session.block.arrays_loop.body iter1 r1
      out1)
    (iter, r, out)

/-- [glaze_helped::dealt::session::block::arrays]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.arrays
  (N : Std.Usize) (r : pingo.wire.Reader) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 N)) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 N) count
  dealt.session.block.arrays_loop { start := 0#usize, «end» := count } r out

/-- [glaze_helped::dealt::session::block::thirteen]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.thirteen_loop.body
  (bits : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← «from» + l
    let i1 ← Slice.index_usize bits i
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← i2 <<< l
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::block::thirteen]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.thirteen_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  («from» : Std.Usize) (out : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, out1) => dealt.session.block.thirteen_loop.body bits «from»
      iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::session::block::thirteen]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.session.block.thirteen
  (bits : Slice Std.U8) («from» : Std.Usize) : Result Std.U16 := do
  dealt.session.block.thirteen_loop
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } bits «from» 0#u16

/-- [glaze_helped::dealt::session::block::steered]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.steered
  (key1 : key.dealt.Key) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) :
  Result (Option glaze.steer.Pick)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  glaze.steer.steer key1.steering mu cells g.d.row.t

/-- [glaze_helped::dealt::session::block::steer_all]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.steer_all_loop.body
  (key1 : key.dealt.Key) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (void : Slice Bool)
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
    let i ← 6#usize * k
    let i1 ← 6#usize * k
    let i2 ← i1 + 6#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U16 256#usize)) cells { start := i, «end» := i2 }
    let pick ← dealt.session.block.steered key1 mu s
    let b ← Slice.index_usize void k
    let pick1 ← if b
                then ok none
                else ok pick
    let out1 ← alloc.vec.Vec.push out pick1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::block::steer_all]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.steer_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.dealt.Key)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (void : Slice Bool) (out : alloc.vec.Vec (Option glaze.steer.Pick)) :
  Result (alloc.vec.Vec (Option glaze.steer.Pick))
  := do
  loop
    (fun (iter1, out1) => dealt.session.block.steer_all_loop.body key1 mu cells
      void iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::session::block::steer_all]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.steer_all
  (key1 : key.dealt.Key) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (void : Slice Bool) :
  Result (alloc.vec.Vec (Option glaze.steer.Pick))
  := do
  let i := Slice.len void
  let out := alloc.vec.Vec.with_capacity (Option glaze.steer.Pick) i
  let i1 := Slice.len void
  dealt.session.block.steer_all_loop { start := 0#usize, «end» := i1 } key1 mu
    cells void out

/-- [glaze_helped::dealt::session::block::approvers]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.approvers
  (key1 : key.dealt.Key) (inside : Bool) (r : pingo.wire.Reader) :
  Result ((core.result.Result Std.U64 pingo.Abort) × pingo.wire.Reader)
  := do
  let (r1, r2) ← names.read_group r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← key.dealt.Key.party key1
    let i1 ← val >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let i3 ← rows.Plan.all g.plan
    let b ← rows.Plan.approving g.plan val i3
    if b
    then
      if (i2 = 1#u64) = inside
      then ok (core.result.Result.Ok val, r2)
      else ok (core.result.Result.Err pingo.Abort.Refused, r2)
    else ok (core.result.Result.Err pingo.Abort.Refused, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::dealt::session::block::bind]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.bind
  (key1 : key.dealt.Key) (p : (dealt.session.Rooted × dealt.session.Ready))
  (p1 : (Std.Usize × dealt.session.block.Block))
  (p2 : (Std.U64 × (Array Std.U8 64#usize)))
  (p3 : ((Slice Std.U8) × (Slice Std.U8))) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Rooted)
  := do
  let (pool, ready) := p
  let (cms, padded) := p3
  let (b, block) := p1
  let (approvers, mu) := p2
  match block with
  | dealt.session.block.Block.Rooted _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, pool)
  | dealt.session.block.Block.Committed early drawn =>
    let i ← key.dealt.Key.party key1
    let i1 ← 64#usize * i
    let i2 ← key.dealt.Key.party key1
    let i3 ← 64#usize * i2
    let i4 ← i3 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) cms { start := i1, «end» := i4 }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) drawn.cm ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b1
    then ok (core.result.Result.Err pingo.Abort.Refused, pool)
    else
      let sum ← pingo.names.sum pool.pid b padded
      let ct1 ← names.content ready.linked b mu approvers cms sum
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) drawn.sd
      let s2 ← lift (Array.to_slice a)
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 cms
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 padded
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          dealt.session.block.Block) pool.blocks b
      let v2 :=
        index_mut_back (dealt.session.block.Block.Bound early drawn
          { ct := ct1, mu, cms := v, padded := v1 })
      ok (core.result.Result.Ok out, { pool with blocks := v2 })
  | dealt.session.block.Block.Bound _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, pool)
  | dealt.session.block.Block.Scored _ _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, pool)
  | dealt.session.block.Block.Proved _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, pool)
  | dealt.session.block.Block.Used =>
    ok (core.result.Result.Err pingo.Abort.Refused, pool)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]: loop body 1:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.Pool.commit_loop0_loop0.body
  (bits : Std.U32) (k : Std.Usize) (nonce1 : glaze.nonce.Nonce)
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
    let i8 ← 1#u32 <<< bits
    let i9 ← i8 - 1#u32
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) cells
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 «at»
    let i10 ← lift (i7 &&& i9)
    let v2 := index_mut_back i10
    let cells1 := deref_mut_back v2
    ok (cont (iter1, cells1))

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]: loop 1:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.Pool.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (nonce1 : glaze.nonce.Nonce) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × glaze.nonce.Nonce)
  := do
  loop
    (fun (iter1, cells1) => dealt.session.block.Pool.commit_loop0_loop0.body
      bits k nonce1 iter1 cells1)
    (iter, cells)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]: loop body 2:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.Pool.commit_loop0_loop1.body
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

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]: loop 2:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.Pool.commit_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (nonce1 : glaze.nonce.Nonce)
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, first1) => dealt.session.block.Pool.commit_loop0_loop1.body
      nonce1 iter1 first1)
    (iter, first)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.Pool.commit_loop0.body
  (t : key.Turn) (me : Std.Usize) (ready : dealt.session.Ready) (b : Std.Usize)
  (g : key.Group) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (fixed : alloc.vec.Vec dealt.attempt.Fixed) (draw : glaze.draw.Draw)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.attempt.Fixed) × glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Bool) × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) × (alloc.vec.Vec
    glaze.latent.Latent)) (dealt.session.Ready × key.Group × (alloc.vec.Vec
    dealt.attempt.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Bool) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U32 256#usize)))) × (alloc.vec.Vec glaze.latent.Latent)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, g, fixed, cells, void, nonces, latents))
  | some k =>
    let twist ← dealt.attempt.twist ready.tr b k me
    let b1 ← dealt.attempt.Twist.void twist
    let void1 ← alloc.vec.Vec.push void b1
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.attempt.Fixed) fixed k
    let (latent, draw1, f1) ← dealt.attempt.draw draw f twist
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I128) latent.g { «end» := 256#usize }
    let (nonce1, draw2) ← nonce.build draw1 g.samplers g.public t.shape s
    let i ← pingo.names.CELLS
    let fixed1 := index_mut_back f1
    let (cells1, nonce2) ←
      dealt.session.block.Pool.commit_loop0_loop0
        { start := 0#usize, «end» := i } bits cells k nonce1
    let v := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
    let first ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v
    let first1 ←
      dealt.session.block.Pool.commit_loop0_loop1
        { start := 0#usize, «end» := 5#usize } nonce2 first
    let latents1 ← alloc.vec.Vec.push latents latent
    let nonces1 ← alloc.vec.Vec.push nonces first1
    ok (cont (iter1, fixed1, draw2, cells1, void1, nonces1, latents1))

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.Pool.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (t : key.Turn) (me : Std.Usize)
  (ready : dealt.session.Ready) (b : Std.Usize) (g : key.Group)
  (bits : Std.U32) (fixed : alloc.vec.Vec dealt.attempt.Fixed)
  (draw : glaze.draw.Draw) (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result (dealt.session.Ready × key.Group × (alloc.vec.Vec dealt.attempt.Fixed)
    × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent))
  := do
  loop
    (fun (iter1, fixed1, draw1, cells1, void1, nonces1, latents1) =>
      dealt.session.block.Pool.commit_loop0.body t me ready b g bits iter1
      fixed1 draw1 cells1 void1 nonces1 latents1)
    (iter, fixed, draw, cells, void, nonces, latents)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::commit]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.Pool.commit
  (self : dealt.session.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let me ← key.dealt.Key.party k
  match self.stage with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Ready pool ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, pool1, r2) ← dealt.session.block.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | dealt.session.block.Block.Rooted early =>
        let r3 ← pingo.wire.Reader.done r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let g1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let r4 ← rows.Plan.impl.row g1.plan
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) early.seed
          let (fixed, salts) ←
            dealt.session.fix key1 pool1.pid b a self.layout.attempts
          let draw ← dealt.session.draws key1 pool1.pid b 5#u8 fresh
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
          let s2 ← lift (Array.to_slice (Array.make 2#usize [ b, me ]))
          let v ← pingo.names.input pool1.pid s2
          let s3 := alloc.vec.Vec.deref v
          let a3 := index_mut_back s1
          let sd := deref_mut_back a3
          let a4 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) sd
          let (cm, cells) ← dealt.names.commit g self.layout s3 a4
          let cm1 ←
            ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) cm
          let cells1 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) cells
          let latents :=
            alloc.vec.Vec.with_capacity glaze.latent.Latent
              self.layout.attempts
          let (ready1, g2, fixed1, cells2, void, nonces, latents1) ←
            dealt.session.block.Pool.commit_loop0
              { start := 0#usize, «end» := self.layout.attempts } key1.turn me
              ready b g r4.cell fixed draw1 cells1 (alloc.vec.Vec.new Bool)
              (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec (Array
              Std.U32 256#usize)))) latents
          let i ← dealt.names.cells_len g2 self.layout
          let i1 ← 64#usize + i
          let out := alloc.vec.Vec.with_capacity Std.U8 i1
          let s4 ← lift (Array.to_slice cm1)
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) cells2
          let s5 := alloc.vec.Vec.deref v1
          let out2 ← pingo.wire.pack s5 r4.cell out1
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              dealt.session.block.Block) pool1.blocks b
          let v2 :=
            index_mut_back1 (dealt.session.block.Block.Committed early
              {
                fixed := fixed1,
                salts,
                void,
                latents := latents1,
                nonces,
                sd,
                cm := cm1
              })
          ok (core.result.Result.Ok out2,
            {
              self
                with
                stage :=
                  (dealt.session.Stage.Ready
                    { pool1 with blocks := v2 }
                    ready1)
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r4,
            { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Committed _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Bound _ _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (dealt.session.Stage.Ready pool1 ready) })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::approve]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.Pool.approve
  (self : dealt.session.Pool) (request : Slice Std.U8)
  (approval : session.Approval) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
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
          Std.Usize) key1.groups.set ()
      let b2 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqUsize) s4 s5
      if b2
      then ok (core.result.Result.Err pingo.Abort.Refused, self)
      else
        let i ← key.dealt.Key.party key1
        if approval.party != i
        then ok (core.result.Result.Err pingo.Abort.Refused, self)
        else
          match self.stage with
          | dealt.session.Stage.Named _ _ =>
            ok (core.result.Result.Err pingo.Abort.Refused, self)
          | dealt.session.Stage.Coins _ _ =>
            ok (core.result.Result.Err pingo.Abort.Refused, self)
          | dealt.session.Stage.Rooted _ _ =>
            ok (core.result.Result.Err pingo.Abort.Refused, self)
          | dealt.session.Stage.Tossed _ _ =>
            ok (core.result.Result.Err pingo.Abort.Refused, self)
          | dealt.session.Stage.Linked _ _ =>
            ok (core.result.Result.Err pingo.Abort.Refused, self)
          | dealt.session.Stage.Ready pool ready =>
            let r ← pingo.wire.Reader.new request
            let (r1, pool1, r2) ← dealt.session.block.take pool r
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (r3, r4) ← dealt.session.block.approvers key1 true r2
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let g2 ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    key1.group
                let s6 := alloc.vec.Vec.deref approval.ctx
                let s7 := alloc.vec.Vec.deref approval.message
                let mu ← mldsa.hash.mu g2.public.tr s6 s7
                let r5 ← core.option.Option.ok_or mu pingo.Abort.Refused
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let g3 ←
                    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                      key1.group
                  let i1 ← 64#usize * g3.d.row.t
                  let (r6, r7) ← pingo.wire.Reader.take r4 i1
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val3 =>
                    let g4 ←
                      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                        key1.group
                    let i2 ← dealt.names.cells_len g4 self.layout
                    let (r8, r9) ← pingo.wire.Reader.take r7 i2
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue val4 =>
                      let r10 ← pingo.wire.Reader.done r9
                      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
                      match cf5 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let (r11, r12) ←
                          dealt.session.block.bind key1 (pool1, ready) val
                            (val1, val2) (val3, val4)
                        ok (r11,
                          {
                            self
                              with
                              stage := (dealt.session.Stage.Ready r12 ready)
                          })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r11 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            pingo.Abort) residual
                        ok (r11,
                          {
                            self
                              with
                              stage := (dealt.session.Stage.Ready pool1 ready)
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r10 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          pingo.Abort) residual
                      ok (r10,
                        {
                          self
                            with
                            stage := (dealt.session.Stage.Ready pool1 ready)
                        })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r8 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        pingo.Abort) residual
                    ok (r8,
                      {
                        self
                          with
                          stage := (dealt.session.Stage.Ready pool1 ready)
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      pingo.Abort) residual
                  ok (r6,
                    {
                      self
                        with
                        stage := (dealt.session.Stage.Ready pool1 ready)
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r5,
                  { self with stage := (dealt.session.Stage.Ready pool1 ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r3,
                { self with stage := (dealt.session.Stage.Ready pool1 ready) })
          | dealt.session.Stage.Ended =>
            ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::help]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.Pool.help
  (self : dealt.session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Ready pool ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, pool1, r2) ← dealt.session.block.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r3, r4) ← dealt.session.block.approvers key1 false r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let i ← 64#usize * g.d.row.t
        let (r5, r6) ← pingo.wire.Reader.take r4 i
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let g1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let i1 ← dealt.names.cells_len g1 self.layout
          let (r7, r8) ← pingo.wire.Reader.take r6 i1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r9, r10) ← pingo.wire.Reader.array 64#usize r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let r11 ← pingo.wire.Reader.done r10
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (r12, r13) ←
                  dealt.session.block.bind key1 (pool1, ready) val (val1, val4)
                    (val2, val3)
                ok (r12,
                  { self with stage := (dealt.session.Stage.Ready r13 ready) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r12 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r12,
                  { self with stage := (dealt.session.Stage.Ready pool1 ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r11 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r11,
                { self with stage := (dealt.session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r9,
              { self with stage := (dealt.session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r7,
            { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r5, { self with stage := (dealt.session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (dealt.session.Stage.Ready pool1 ready) })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::score]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.Pool.score_loop.body
  (i : Std.Usize) (t : key.Turn) (p : dealt.engine.Passed)
  (v : alloc.vec.Vec dealt.session.block.Block) (b : Std.Usize)
  (early : dealt.session.block.Early) (v1 : alloc.vec.Vec dealt.attempt.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec glaze.latent.Latent)
  (v4 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (g : key.Group)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (draw : glaze.draw.Draw)
  (scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (out : alloc.vec.Vec Std.U8) (sent : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U16)) ((core.result.Result (alloc.vec.Vec Std.U8)
    pingo.Abort) × dealt.engine.Passed × (alloc.vec.Vec
    dealt.session.block.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.session.block.Block) v b
    let v5 :=
      index_mut_back (dealt.session.block.Block.Scored early
        {
          fixed := v1,
          salts := z,
          void := v2,
          latents := v3,
          nonces := v4,
          sd := z1,
          cm := a
        } a1 { picks, scores, sent })
    ok (done (core.result.Result.Ok out, p, v5))
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        glaze.steer.Pick)) picks k
    match o1 with
    | none =>
      let a2 ← lift (core.num.U16.to_le_bytes 0#u16)
      let s ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let (v5, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) scores
      let v6 ← alloc.vec.Vec.push v5 0#i64
      let sent1 ← alloc.vec.Vec.push sent 0#u16
      let scores1 := deref_mut_back v6
      ok (cont (iter1, draw, scores1, out1, sent1))
    | some p1 =>
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze.latent.Latent) v3 k
      let (o2, draw1) ← pingo.score.rounded draw g.d t.shape.kappa p1.c l
      let r ← core.option.Option.ok_or o2 pingo.Abort.Own
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref p.own
        let i1 ← b * i
        let i2 ← i1 + k
        let i3 ← pingo.params.SCORE_BITS * i2
        let mask ← dealt.session.block.thirteen s i3
        let i4 ← lift (IScalar.hcast .U16 val)
        let i5 ← dealt.relation.LIFT
        let i6 ← lift (IScalar.hcast .U16 i5)
        let lifted ← lift (core.num.U16.wrapping_add i4 i6)
        let i7 ← lift (core.num.U16.wrapping_sub lifted mask)
        let i8 ← 1#u16 <<< pingo.params.SCORE_BITS
        let i9 ← i8 - 1#u16
        let i10 ← lift (i7 &&& i9)
        let o3 ← ct.open core.marker.CopyU16 i10
        let a2 ← lift (core.num.U16.to_le_bytes o3)
        let s1 ← lift (Array.to_slice a2)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
        let (v5, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) scores
        let v6 ← alloc.vec.Vec.push v5 val
        let sent1 ← alloc.vec.Vec.push sent o3
        let scores1 := deref_mut_back v6
        ok (cont (iter1, draw1, scores1, out1, sent1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (done (r1, p, v))

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::score]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.Pool.score_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (t : key.Turn)
  (p : dealt.engine.Passed) (v : alloc.vec.Vec dealt.session.block.Block)
  (b : Std.Usize) (early : dealt.session.block.Early)
  (v1 : alloc.vec.Vec dealt.attempt.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec glaze.latent.Latent)
  (v4 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (z1 : zeroize.Zeroizing (Array Std.U8 48#usize))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (g : key.Group)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick)) (draw : glaze.draw.Draw)
  (scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (out : alloc.vec.Vec Std.U8) (sent : alloc.vec.Vec Std.U16) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.engine.Passed × (alloc.vec.Vec dealt.session.block.Block))
  := do
  loop
    (fun (iter1, draw1, scores1, out1, sent1) =>
      dealt.session.block.Pool.score_loop.body i t p v b early v1 z v2 v3 v4 z1
      a a1 g picks iter1 draw1 scores1 out1 sent1)
    (iter, draw, scores, out, sent)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::score]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.Pool.score
  (self : dealt.session.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Ready pool _ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, pool1, r2) ← dealt.session.block.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | dealt.session.block.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
      | dealt.session.block.Block.Committed _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
      | dealt.session.block.Block.Bound early drawn bound =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← dealt.session.block.arrays 48#usize r2 g1.d.row.t
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r5 ← pingo.wire.Reader.done r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s := alloc.vec.Vec.deref bound.cms
            let s1 := alloc.vec.Vec.deref bound.padded
            let s2 := alloc.vec.Vec.deref val1
            let r6 ← dealt.names.open g self.layout pool1.pid b s s1 s2
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s3 := alloc.vec.Vec.deref val2
              let s4 := alloc.vec.Vec.deref drawn.void
              let picks ← dealt.session.block.steer_all key1 bound.mu s3 s4
              let draw ← dealt.session.draws key1 pool1.pid b 7#u8 fresh
              let v := alloc.vec.Vec.with_capacity Std.I64 self.layout.attempts
              let scores ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
              let i ← 2#usize * self.layout.attempts
              let out := alloc.vec.Vec.with_capacity Std.U8 i
              let (r7, p, v1) ←
                dealt.session.block.Pool.score_loop
                  { start := 0#usize, «end» := self.layout.attempts }
                  self.layout.attempts key1.turn pool1.passed pool1.blocks b
                  early drawn.fixed drawn.salts drawn.void drawn.latents
                  drawn.nonces drawn.sd drawn.cm bound.ct g picks draw scores
                  out (alloc.vec.Vec.new Std.U16)
              ok (r7,
                {
                  self
                    with
                    stage :=
                      (dealt.session.Stage.Ready
                        { pool1 with passed := p, blocks := v1 }
                        _ready)
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r7,
                { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r6,
              { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r5,
            { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
      | dealt.session.block.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
      | dealt.session.block.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
      | dealt.session.block.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (dealt.session.Stage.Ready pool1 _ready) })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::prove]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.Pool.prove_loop.body
  (path : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (proof : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done proof)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) path i
    let s ← lift (Array.to_slice a)
    let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s
    ok (cont (iter1, proof1))

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::prove]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.Pool.prove_loop
  (iter : core.ops.range.Range Std.Usize) (proof : alloc.vec.Vec Std.U8)
  (path : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, proof1) => dealt.session.block.Pool.prove_loop.body path iter1
      proof1)
    (iter, proof)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::prove]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.Pool.prove
  (self : dealt.session.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let me ← key.dealt.Key.party k
  match self.stage with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Ready pool ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, pool1, r2) ← dealt.session.block.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | dealt.session.block.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Committed _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Bound _ _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Scored early drawn ct1 scored =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← dealt.session.block.attempt_of r2 self.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← dealt.session.block.scores r4 g.d.row.t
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
                let i ← b * self.layout.attempts
                let number ← i + val1
                let i1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.U16) val2 me
                if i1 != sent
                then
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    {
                      self
                        with
                        stage := (dealt.session.Stage.Ready pool1 ready)
                    })
                else
                  let i2 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) pool1.passed.coins.masked number
                  let s := alloc.vec.Vec.deref val2
                  let b1 ← dealt.names.passes g i2 s
                  if b1
                  then
                    let twist ← dealt.attempt.twist ready.tr b val1 me
                    let matrix ← dealt.attempt.Twist.matrix twist
                    let s1 := alloc.vec.Vec.deref pool1.passed.own
                    let i3 ← pingo.params.SCORE_BITS * number
                    let mask ← dealt.session.block.thirteen s1 i3
                    let s2 := alloc.vec.Vec.deref pool1.passed.own
                    let i4 ← dealt.session.first_twin self.layout
                    let i5 ← pingo.params.SCORE_BITS * b
                    let i6 ← i4 + i5
                    let twins ← dealt.session.block.thirteen s2 i6
                    let i7 ← lift (mask ^^^ twins)
                    let chi ← ct.open core.marker.CopyU16 i7
                    let s3 ←
                      lift (Array.to_slice (Array.make 2#usize [ b, me ]))
                    let v ← pingo.names.input pool1.pid s3
                    let s4 := alloc.vec.Vec.deref v
                    let s5 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                        val3.c_tilde { «end» := pingo.names.HASH }
                    let «name» ← pingo.names.statement s4 ct1 val1 s5
                    let s6 := alloc.vec.Vec.deref «name»
                    let s7 := alloc.vec.Vec.deref matrix
                    let a ← key.Turn.kappa_half key1.turn
                    let kappa ←
                      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize
                        128#usize (zeroize.Zeroize.Blanket
                        I64.Insts.ZeroizeDefaultIsZeroes)) a
                    let fixed ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice
                        dealt.attempt.Fixed) drawn.fixed val1
                    let latent ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice
                        glaze.latent.Latent) drawn.latents val1
                    let i8 ← pingo.latent.radius latent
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
                    let i9 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 val1
                    let draw ← dealt.session.draws key1 pool1.pid b 8#u8 fresh
                    let i10 ← dealt.relation.MASKS
                    let zero ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeToUsizeSlice
                        dealt.fp.Fp) early.made.zero { «end» := i10 }
                    let n ← dealt.relation.Numbers.new g.d
                    let (r9, _) ←
                      dealt.relation.prove n
                        {
                          «name» := s6,
                          c := val3.c,
                          rotation := s7,
                          shifts := twist.shifts,
                          sent,
                          chi
                        }
                        {
                          a := fixed.base.a,
                          u := fixed.u,
                          shell := latent.shell,
                          radius := i8,
                          kappa := a1,
                          score := i9,
                          mask,
                          twins
                        } zero draw
                    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                    match cf5 with
                    | core.ops.control_flow.ControlFlow.Continue val4 =>
                      let v2 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (Array.Insts.ZeroizeZeroize 32#usize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes))) drawn.salts
                      let a2 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                          32#usize)) v2 val1
                      let s8 ← lift (Array.to_slice a2)
                      let proof ←
                        alloc.slice.Slice.to_vec core.clone.CloneU8 s8
                      let s9 := alloc.vec.Vec.deref early.nodes
                      let path ← pingo.tree.path s9 val1
                      let i11 := alloc.vec.Vec.len path
                      let proof1 ←
                        dealt.session.block.Pool.prove_loop
                          { start := 0#usize, «end» := i11 } proof path
                      let s10 ← lift (Array.to_slice early.made.root)
                      let proof2 ←
                        alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                          proof1 s10
                      let a3 ← lift (core.num.U16.to_le_bytes chi)
                      let s11 ← lift (Array.to_slice a3)
                      let proof3 ←
                        alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                          proof2 s11
                      let s12 := alloc.vec.Vec.deref val4
                      let proof4 ←
                        alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                          proof3 s12
                      let s13 := alloc.vec.Vec.deref proof4
                      ct.open_slice core.marker.CopyU8 s13
                      let out ←
                        alloc.vec.CloneVec.clone core.clone.CloneU8 proof4
                      let s14 := alloc.vec.Vec.deref early.made.listing
                      let out1 ←
                        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
                          s14
                      let (nonce1, _) ←
                        alloc.vec.Vec.swap_remove Global drawn.nonces val1
                      let (_, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice
                          dealt.session.block.Block) pool1.blocks b
                      let v3 :=
                        index_mut_back (dealt.session.block.Block.Proved
                          {
                            ct := ct1,
                            k := val1,
                            pick := val3,
                            sent,
                            proof := proof4,
                            shifts := twist.shifts,
                            matrix,
                            made := early.made,
                            nonce := nonce1
                          })
                      ok (core.result.Result.Ok out1,
                        {
                          self
                            with
                            stage :=
                              (dealt.session.Stage.Ready
                                { pool1 with blocks := v3 }
                                ready)
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r10 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          pingo.Abort) residual
                      ok (r10,
                        {
                          self
                            with
                            stage := (dealt.session.Stage.Ready pool1 ready)
                        })
                  else
                    ok (core.result.Result.Err pingo.Abort.Refused,
                      {
                        self
                          with
                          stage := (dealt.session.Stage.Ready pool1 ready)
                      })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r9,
                  { self with stage := (dealt.session.Stage.Ready pool1 ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r8,
                { self with stage := (dealt.session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r7,
              { self with stage := (dealt.session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r5,
            { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Proved _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (dealt.session.Stage.Ready pool1 ready) })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::dealt::session::block::read_proof]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.read_proof
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (pid : Array Std.U8 64#usize) (mine : dealt.session.block.Proved)
  (b : Std.Usize) (p : Std.Usize) (r : pingo.wire.Reader) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    pingo.Abort) × pingo.wire.Reader)
  := do
  let i ← key.dealt.Key.party key1
  if p = i
  then
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 mine.proof
    ok (core.result.Result.Ok (v, alloc.vec.Vec.new Std.U8), r)
  else
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let d ← dealt.names.block_deal g pid b p
    let i1 ← dealt.names.proof_len layout
    let i2 ← key.dealt.Key.party key1
    dealt.session.read_dealt d i1 i2 r

/-- [glaze_helped::dealt::session::block::read_proofs]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.read_proofs_loop.body
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (layout : pingo.engine.Layout)
  (pid : Array Std.U8 64#usize) (own : dealt.session.block.Proved)
  (iter : core.ops.range.Range Std.Usize) (call : dealt.session.block.Call)
  (r : pingo.wire.Reader) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    dealt.session.block.Call × pingo.wire.Reader) ((core.result.Result Unit
    pingo.Abort) × dealt.session.block.Call × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), call, r))
  | some p =>
    let (r1, r2) ←
      dealt.session.block.read_proof
        { group := a, steering := t, groups := g, turn := t1 } layout pid own
        call.b p r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (proof, part) := val
      let v ← alloc.vec.Vec.push call.proofs proof
      let v1 ← alloc.vec.Vec.push call.parts part
      ok (cont (iter1, { call with proofs := v, parts := v1 }, r2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, call, r2))

/-- [glaze_helped::dealt::session::block::read_proofs]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.read_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (t : glaze.steer.Table) (g : dealt.groups.Groups) (t1 : key.Turn)
  (layout : pingo.engine.Layout) (pid : Array Std.U8 64#usize)
  (own : dealt.session.block.Proved) (call : dealt.session.block.Call)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.block.Call ×
    pingo.wire.Reader)
  := do
  loop
    (fun (iter1, call1, r1) => dealt.session.block.read_proofs_loop.body a t g
      t1 layout pid own iter1 call1 r1)
    (iter, call, r)

/-- [glaze_helped::dealt::session::block::read_proofs]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.read_proofs
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (pid : Array Std.U8 64#usize) (own : dealt.session.block.Proved)
  (call : dealt.session.block.Call) (r : pingo.wire.Reader) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.block.Call ×
    pingo.wire.Reader)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  dealt.session.block.read_proofs_loop { start := 0#usize, «end» := g.d.row.t }
    key1.group key1.steering key1.groups key1.turn layout pid own call r

/-- [glaze_helped::dealt::session::block::decode]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.decode
  (layout : pingo.engine.Layout) (bytes : Slice Std.U8) :
  Result (core.result.Result dealt.session.block.Proof pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let (r1, r2) ← pingo.wire.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← pingo.tree.depth layout.attempts
    let (r3, r4) ← dealt.session.block.arrays 64#usize r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pingo.wire.Reader.array 64#usize r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← pingo.wire.Reader.score r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i1 ← dealt.relation.BODY
          let (r9, r10) ← pingo.wire.Reader.take r8 i1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r11 ← dealt.relation.read val4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let r12 ← pingo.wire.Reader.done r10
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok
                  {
                    salt := val,
                    path := val1,
                    root := val2,
                    chi := val3,
                    body := val5
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  dealt.session.block.Proof (core.convert.FromSame pingo.Abort)
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                dealt.session.block.Proof (core.convert.FromSame pingo.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dealt.session.block.Proof (core.convert.FromSame pingo.Abort)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            dealt.session.block.Proof (core.convert.FromSame pingo.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dealt.session.block.Proof (core.convert.FromSame pingo.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dealt.session.block.Proof (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dealt.session.block.Proof (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::session::block::keep_blinds]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.keep_blinds
  (call : dealt.session.block.Call) (residues : Slice dealt.fp.Fp)
  (small : Slice Std.U8) :
  Result dealt.session.block.Call
  := do
  let i := Slice.len residues
  let i1 ← dealt.relation.MASKS
  if i > i1
  then
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
        call.blinds
    let i2 ← dealt.relation.MASKS
    let e ← dealt.fp.Ext.at residues i2
    let b ← dealt.gf.Big.of small
    let v1 ← alloc.vec.Vec.push v (e, b)
    let z := deref_mut_back v1
    ok { call with blinds := z }
  else ok call

/-- [glaze_helped::dealt::session::block::point]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.point
  (_call : dealt.session.block.Call) (numbers : dealt.relation.Numbers)
  (st : dealt.relation.Statement) (body : dealt.relation.Body)
  (masks : Slice dealt.fp.Fp) (kappa : Slice dealt.fp.Fp)
  (twins : Slice dealt.fp.Fp) :
  Result dealt.fp.Ext
  := do
  dealt.relation.point numbers st body masks kappa twins

/-- [glaze_helped::dealt::session::block::drafted]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.drafted
  (key1 : key.dealt.Key) (deal : dealt.deal.Deal)
  (ahead1 : Option dealt.deal.Drafts) :
  Result dealt.deal.Drafts
  := do
  match ahead1 with
  | none => dealt.deal.Deal.drafts deal key1.groups
  | some drafts => ok drafts

/-- [glaze_helped::dealt::session::block::check]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.check
  (key1 : key.dealt.Key) (p : (dealt.session.Rooted × dealt.session.Ready))
  (mine : dealt.session.block.Proved) (call : dealt.session.block.Call)
  (p1 : Std.Usize) (proof : dealt.session.block.Proof) :
  Result ((core.result.Result dealt.fp.Ext pingo.Abort) ×
    dealt.session.block.Call)
  := do
  let (pool, ready) := p
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let s ← lift (Array.to_slice (Array.make 2#usize [ call.b, p1 ]))
  let block ← pingo.names.input pool.pid s
  let s1 := alloc.vec.Vec.deref block
  let s2 ← dealt.relation.Body.leaf proof.body
  let leaf ← dealt.names.leaf s1 mine.k proof.salt s2
  let s3 := alloc.vec.Vec.deref block
  let s4 := alloc.vec.Vec.deref block
  let s5 := alloc.vec.Vec.deref proof.path
  let a ← pingo.tree.root s4 leaf mine.k s5
  let top ← dealt.names.block_root s3 a proof.root
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) pool.common p1
  let s6 := alloc.vec.Vec.deref v
  let i ← 64#usize * call.b
  let a1 ← dealt.session.digest_at s6 i
  let rooted ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 top a1
  if rooted
  then
    let s7 := alloc.vec.Vec.deref block
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
        mine.pick.c_tilde { «end» := pingo.names.HASH }
    let «name» ← pingo.names.statement s7 mine.ct mine.k s8
    let sent ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        call.scores p1
    let numbers ← dealt.relation.Numbers.new g.d
    let i1 ← pingo.params.SCORE_BITS * call.b
    let «from» ← pingo.params.KAPPA + i1
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        dealt.fp.Fp)) pool.pooled p1
    let kappa ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        dealt.fp.Fp) v1 { «end» := pingo.params.KAPPA }
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        dealt.fp.Fp)) pool.pooled p1
    let i2 ← «from» + pingo.params.SCORE_BITS
    let twins ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        dealt.fp.Fp) v2 { start := «from», «end» := i2 }
    let i3 ← key.dealt.Key.party key1
    if p1 = i3
    then
      let s9 := alloc.vec.Vec.deref mine.made.own
      let s10 := alloc.vec.Vec.deref mine.made.own_small
      let call1 ← dealt.session.block.keep_blinds call s9 s10
      let s11 := alloc.vec.Vec.deref «name»
      let s12 := alloc.vec.Vec.deref mine.matrix
      let i4 ← dealt.relation.MASKS
      let s13 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          dealt.fp.Fp) mine.made.own { «end» := i4 }
      let e ←
        dealt.session.block.point call1 numbers
          {
            «name» := s11,
            c := mine.pick.c,
            rotation := s12,
            shifts := mine.shifts,
            sent,
            chi := proof.chi
          } proof.body s13 kappa twins
      ok (core.result.Result.Ok e, call1)
    else
      let twist ← dealt.attempt.twist ready.tr call.b mine.k p1
      let b ← dealt.attempt.Twist.void twist
      if b
      then ok (core.result.Result.Err pingo.Abort.Test, call)
      else
        let deal ← dealt.names.block_deal g pool.pid call.b p1
        let (o, v3) ← alloc.vec.Vec.pop Global call.ahead
        let drafts ← dealt.session.block.drafted key1 deal o
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) call.parts p1
        let s9 := alloc.vec.Vec.deref v4
        let r ← dealt.deal.Deal.points deal drafts proof.root s9
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s10 := alloc.vec.Vec.deref val.residues
          let s11 := alloc.vec.Vec.deref val.small
          let call1 ←
            dealt.session.block.keep_blinds { call with ahead := v3 } s10 s11
          let matrix ← dealt.attempt.Twist.matrix twist
          let s12 := alloc.vec.Vec.deref «name»
          let s13 := alloc.vec.Vec.deref matrix
          let i4 ← dealt.relation.MASKS
          let s14 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              dealt.fp.Fp) val.residues { «end» := i4 }
          let e ←
            dealt.session.block.point call1 numbers
              {
                «name» := s12,
                c := mine.pick.c,
                rotation := s13,
                shifts := twist.shifts,
                sent,
                chi := proof.chi
              } proof.body s14 kappa twins
          ok (core.result.Result.Ok e, call1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dealt.fp.Ext (core.convert.FromSame pingo.Abort) residual
          ok (r1, { call with ahead := v3 })
  else ok (core.result.Result.Err pingo.Abort.Test, call)

/-- [glaze_helped::dealt::session::block::add_proof]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.add_proof
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (both : (dealt.session.Rooted × dealt.session.Ready))
  (mine : dealt.session.block.Proved) (call : dealt.session.block.Call)
  (p : Std.Usize) (weights : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.block.Call ×
    mldsa.keccak.Stream)
  := do
  let (r, _) := both
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) call.proofs p
  let s := alloc.vec.Vec.deref v
  let r1 ← dealt.session.block.decode layout s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, call1) ← dealt.session.block.check key1 both mine call p val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (e, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
          dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) call1.delta
      let (e1, weights1) ← dealt.fp.Ext.draw weights
      let e2 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e1 val1
      let e3 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e e2
      let ((_, b), deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
          dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) call1.delta
      let i ← call1.b * layout.attempts
      let i1 ← i + mine.k
      let i2 ← pingo.params.SCORE_BITS * i1
      let i3 ← dealt.session.first_twin layout
      let i4 ← pingo.params.SCORE_BITS * call1.b
      let i5 ← i3 + i4
      let points ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) r.passed.points p
      let i6 ← Array.index_usize (Array.make 2#usize [ i2, i5 ]) 0#usize
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) points { start := i6 }
      let i7 ← Array.index_usize (Array.make 2#usize [ i2, i5 ]) 1#usize
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) points { start := i7 }
      let (gaps, weights2) ← dealt.relation.small val.chi s1 s2 weights1
      let z := deref_mut_back (e3, b)
      let (_, b1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
          dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) z
      let b2 ← dealt.gf.Big.plus b1 gaps
      let ((e4, _), deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
          dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) z
      let z1 := deref_mut_back1 (e4, b2)
      ok (core.result.Result.Ok (), { call1 with delta := z1 }, weights2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r3, call1, weights)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r2, call, weights)

/-- [glaze_helped::dealt::session::block::add_proofs]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.add_proofs_loop.body
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (r : dealt.session.Rooted) (r1 : dealt.session.Ready)
  (mine : dealt.session.block.Proved) (iter : core.ops.range.Range Std.Usize)
  (call : dealt.session.block.Call) (weights : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    dealt.session.block.Call × mldsa.keccak.Stream) ((core.result.Result Unit
    pingo.Abort) × dealt.session.block.Call × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), call, weights))
  | some p =>
    let (r2, call1, weights1) ←
      dealt.session.block.add_proof key1 layout (r, r1) mine call p weights
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, call1, weights1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, call1, weights1))

/-- [glaze_helped::dealt::session::block::add_proofs]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.add_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.dealt.Key)
  (layout : pingo.engine.Layout) (r : dealt.session.Rooted)
  (r1 : dealt.session.Ready) (mine : dealt.session.block.Proved)
  (call : dealt.session.block.Call) (weights : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.block.Call ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, call1, weights1) => dealt.session.block.add_proofs_loop.body
      key1 layout r r1 mine iter1 call1 weights1)
    (iter, call, weights)

/-- [glaze_helped::dealt::session::block::add_proofs]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.add_proofs
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (both : (dealt.session.Rooted × dealt.session.Ready))
  (mine : dealt.session.block.Proved) (call : dealt.session.block.Call)
  (weights : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.block.Call ×
    mldsa.keccak.Stream)
  := do
  let (r, r1) := both
  let i := alloc.vec.Vec.len call.proofs
  dealt.session.block.add_proofs_loop { start := 0#usize, «end» := i } key1
    layout r r1 mine call weights

/-- [glaze_helped::dealt::session::block::shared]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.shared
  (key1 : key.dealt.Key) (vw : Array Std.U8 64#usize) (keeper : Std.Usize)
  (signer : Std.Usize) (other : Std.Usize) :
  Result (dealt.fp.Ext × dealt.gf.Big)
  := do
  let (seed, pair) ← dealt.groups.Groups.pair key1.groups other
  let s ← lift (Array.to_slice (Array.make 2#usize [ keeper, signer ]))
  let input ← pingo.names.input vw s
  let s1 := alloc.vec.Vec.deref input
  let s2 ← pingo.stream.one (Rust.toStr "pingo/dealt-key-prime") seed pair s1
  let (prime, _) ← dealt.fp.Ext.draw s2
  let s3 := alloc.vec.Vec.deref input
  let s4 ← pingo.stream.one (Rust.toStr "pingo/dealt-key-binary") seed pair s3
  let (b, _) ← dealt.gf.Big.draw s4
  ok (prime, b)

/-- [glaze_helped::dealt::session::block::toward]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.toward_loop0.body
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (vw : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  (me : Std.Usize) (prime : dealt.fp.Ext) (binary : dealt.gf.Big)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))) (zeroize.Zeroizing
    (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
        out
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))) z
    let (e, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) v1 m
    let e1 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e prime
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))) z
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) v2 m
    let b1 ← dealt.gf.Big.times b binary
    let v3 ← alloc.vec.Vec.push v (e1, b1)
    if m != me
    then
      let part ←
        dealt.session.block.shared
          { group := a, steering := t, groups := g, turn := t1 } vw m me m
      let out1 := deref_mut_back v3
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
          (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
          out1
      let (e2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (dealt.fp.Ext × dealt.gf.Big)) v4 m
      let (e3, b2) := part
      let e4 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e2 e3
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
          (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
          out1
      let (_, b3) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (dealt.fp.Ext × dealt.gf.Big)) v5 m
      let b4 ← dealt.gf.Big.plus b3 b2
      let (v6, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
          (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
          out1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (dealt.fp.Ext × dealt.gf.Big)) v6 m
      let v7 := index_mut_back (e4, b4)
      let out2 := deref_mut_back1 v7
      ok (cont (iter1, out2))
    else let out1 := deref_mut_back v3
         ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::block::toward]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.toward_loop0
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (t : glaze.steer.Table) (g : dealt.groups.Groups) (t1 : key.Turn)
  (vw : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  (me : Std.Usize) (prime : dealt.fp.Ext) (binary : dealt.gf.Big)
  (out : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  := do
  loop
    (fun (iter1, out1) => dealt.session.block.toward_loop0.body a t g t1 vw z
      me prime binary iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::session::block::toward]: loop body 2:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.toward_loop1_loop0.body
  (me : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  (one : mldsa.keccak.Stream) (two : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))) × mldsa.keccak.Stream ×
    mldsa.keccak.Stream) (zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext ×
    dealt.gf.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (pad, one1) ← dealt.fp.Ext.draw one
    let moved ←
      if other > me
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
            (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))) out
        let (e, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (dealt.fp.Ext × dealt.gf.Big)) v m
        dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e pad
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
            (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))) out
        let (e, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (dealt.fp.Ext × dealt.gf.Big)) v m
        dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e pad
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) v m
    let (b1, two1) ← dealt.gf.Big.draw two
    let b2 ← dealt.gf.Big.plus b b1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (dealt.fp.Ext × dealt.gf.Big)) v1 m
    let v2 := index_mut_back (moved, b2)
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1, one1, two1))

/-- [glaze_helped::dealt::session::block::toward]: loop 2:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.toward_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  (other : Std.Usize) (one : mldsa.keccak.Stream) (two : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  := do
  loop
    (fun (iter1, out1, one1, two1) =>
      dealt.session.block.toward_loop1_loop0.body me other iter1 out1 one1
      two1)
    (iter, out, one, two)

/-- [glaze_helped::dealt::session::block::toward]: loop body 1:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.toward_loop1.body
  (g : dealt.groups.Groups) (vw : Array Std.U8 64#usize) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))) (zeroize.Zeroizing
    (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some other =>
    if other != me
    then
      let (seed, pair) ← dealt.groups.Groups.pair g other
      let s ← lift (Array.to_slice vw)
      let one ← pingo.stream.one (Rust.toStr "pingo/dealt-pad-prime") seed pair s
      let s1 ← lift (Array.to_slice vw)
      let two ← pingo.stream.one (Rust.toStr "pingo/dealt-pad-binary") seed pair s1
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
          (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
          out
      let i := alloc.vec.Vec.len v
      let out1 ←
        dealt.session.block.toward_loop1_loop0 { start := 0#usize, «end» := i }
          me out other one two
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::dealt::session::block::toward]: loop 1:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.toward_loop1
  (iter : core.ops.range.Range Std.Usize) (g : dealt.groups.Groups)
  (vw : Array Std.U8 64#usize) (me : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  := do
  loop
    (fun (iter1, out1) => dealt.session.block.toward_loop1.body g vw me iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::session::block::toward]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.toward
  (key1 : key.dealt.Key) (vw : Array Std.U8 64#usize)
  (call : dealt.session.block.Call) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let me ← key.dealt.Key.party key1
  let (e, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))
      call.delta
  let f ← dealt.fp.lagrange g.d.row.t me
  let prime ← dealt.fp.Ext.scale e f
  let (_, b) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))
      call.delta
  let i ← dealt.gf.lagrange g.d.row.t me
  let binary ← dealt.gf.Big.scale b i
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
      call.blinds
  let i1 := alloc.vec.Vec.len v
  let v1 := alloc.vec.Vec.with_capacity (dealt.fp.Ext × dealt.gf.Big) i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))) v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
      call.blinds
  let i2 := alloc.vec.Vec.len v2
  let out1 ←
    dealt.session.block.toward_loop0 { start := 0#usize, «end» := i2 }
      key1.group key1.steering key1.groups key1.turn vw call.blinds me prime
      binary out
  dealt.session.block.toward_loop1 { start := 0#usize, «end» := g.d.row.t }
    key1.groups vw me out1

/-- [glaze_helped::dealt::session::block::respond]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.respond_loop0.body
  (t : key.Turn)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (key.Turn × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, z1))
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) t.share l
    let a1 ← mldsa.ring.multiply c a
    let v1 ← alloc.vec.Vec.push v a1
    let z2 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z2
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v2 l
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v3 l
    let a4 ← mldsa.ring.add_assign a2 a3
    let v4 := index_mut_back a4
    let z3 := deref_mut_back1 v4
    ok (cont (iter1, z3))

/-- [glaze_helped::dealt::session::block::respond]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (t : key.Turn)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (c : Array Std.U32 256#usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (key.Turn × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  loop
    (fun (iter1, z2) => dealt.session.block.respond_loop0.body t z c iter1 z2)
    (iter, z1)

/-- [glaze_helped::dealt::session::block::respond]: loop body 1:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.respond_loop1.body
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (vw : Array Std.U8 64#usize)
  (i : Std.Usize) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (keys : zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (zeroize.Zeroizing
    (dealt.fp.Ext × dealt.gf.Big))) ((zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U32 256#usize))) × (zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, keys))
  | some other =>
    if other != me
    then
      let (seed, pair) ← dealt.groups.Groups.pair g other
      let s ← lift (Array.to_slice vw)
      let s1 ← pingo.stream.one (Rust.toStr "pingo/mask") seed pair s
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) z
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let (_, s3) ← pingo.names.shift s1 (other > me) s2
      if me <= i
      then
        let part ←
          dealt.session.block.shared
            { group := a, steering := t, groups := g, turn := t1 } vw me other
            other
        let (e, _) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) keys
        let (e1, b) := part
        let e2 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e e1
        let (_, b1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) keys
        let b2 ← dealt.gf.Big.plus b1 b
        let (_, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) keys
        let keys1 := deref_mut_back2 (e2, b2)
        let v1 := deref_mut_back1 s3
        let z1 := deref_mut_back v1
        ok (cont (iter1, z1, keys1))
      else
        let v1 := deref_mut_back1 s3
        let z1 := deref_mut_back v1
        ok (cont (iter1, z1, keys))
    else ok (cont (iter1, z, keys))

/-- [glaze_helped::dealt::session::block::respond]: loop 1:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.respond_loop1
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (t : glaze.steer.Table) (g : dealt.groups.Groups) (t1 : key.Turn)
  (vw : Array Std.U8 64#usize) (i : Std.Usize) (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (keys : zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) ×
    (zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big)))
  := do
  loop
    (fun (iter1, z1, keys1) => dealt.session.block.respond_loop1.body a t g t1
      vw i me iter1 z1 keys1)
    (iter, z, keys)

/-- [glaze_helped::dealt::session::block::respond]: loop body 2:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.respond_loop2.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let s ← lift (Array.to_slice a)
    let out1 ← pingo.wire.pack s 23#u32 out
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::block::respond]: loop 2:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.respond_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.session.block.respond_loop2.body z iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::session::block::respond]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.respond
  (key1 : key.dealt.Key) (p : dealt.session.block.Proved)
  (vw : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let me ← key.dealt.Key.party key1
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) p.pick.c_tilde
      { «end» := pingo.names.HASH }
  let (c, _) ← pingo.names.challenge s
  let v := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let (t, z1) ←
    dealt.session.block.respond_loop0 { start := 0#usize, «end» := 5#usize }
      key1.turn p.nonce c z
  let keys ←
    zeroize.Zeroizing.new (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) (dealt.fp.Ext.ZERO,
      dealt.gf.Big.ZERO)
  let (z2, keys1) ←
    dealt.session.block.respond_loop1 { start := 0#usize, «end» := g.d.row.t }
      key1.group key1.steering key1.groups t vw g.d.row.f me z1 keys
  let z3 ←
    if me <= g.d.row.f
    then
      do
      let (e, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
          dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) keys1
      let (_, b) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
          dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) keys1
      let s1 ← dealt.names.lock vw me e b
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) z2
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let (_, s3) ← pingo.names.shift s1 true s2
      let v2 := deref_mut_back1 s3
      ok (deref_mut_back v2)
    else ok z2
  dealt.session.block.respond_loop2 { start := 0#usize, «end» := 5#usize } out
    z3

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::answer]: loop body 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.block.Pool.answer_loop.body
  (parts : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
        parts
    let (e, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) v m
    let out1 ← dealt.fp.Ext.encode e out
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
        (zeroize.Zeroize.Blanket dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
        parts
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) v1 m
    let out2 ← dealt.gf.Big.encode b out1
    ok (cont (iter1, out2))

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::answer]: loop 0:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.block.Pool.answer_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.session.block.Pool.answer_loop.body parts iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::session::block::{glaze_helped::dealt::session::Pool}::answer]:
    Source: 'glaze/helped/src/dealt/session/block.rs' -/
def _root_.glaze_helped.dealt.session.block.Pool.answer
  (self : dealt.session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Ready pool ready =>
    let r ← pingo.wire.Reader.new request
    let (r1, pool1, r2) ← dealt.session.block.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | dealt.session.block.Block.Rooted _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Committed _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Bound _ _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Proved mine =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← dealt.session.block.attempt_of r2 self.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← pingo.wire.Reader.array 48#usize r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r7, r8) ← dealt.session.block.scores r6 g1.d.row.t
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let v :=
                alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) g1.d.row.t
              let v1 :=
                alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) g1.d.row.t
              let (v2, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec dealt.deal.Drafts)) pool1.ahead b
              let (v3, v4) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                  dealt.deal.Drafts) v2
              let z ←
                zeroize.Zeroizing.new (Pair.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket
                  dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                  (zeroize.Zeroize.Blanket
                  dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))
                  (dealt.fp.Ext.ZERO, dealt.gf.Big.ZERO)
              let i ← g.d.row.f + 1#usize
              let v5 :=
                alloc.vec.Vec.with_capacity (dealt.fp.Ext × dealt.gf.Big) i
              let z1 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                  (zeroize.Zeroize.Blanket
                  dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))) v5
              let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v3)
              let s1 ← lift (core.slice.Slice.reverse s)
              if val1 != mine.k
              then
                let v6 := index_mut_back v4
                ok (core.result.Result.Err pingo.Abort.Refused,
                  {
                    self
                      with
                      stage :=
                        (dealt.session.Stage.Ready
                          { pool1 with ahead := v6 }
                          ready)
                  })
              else
                let s2 ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeFullSlice Std.U8)) val2 ()
                let s3 ←
                  core.array.Array.index (core.ops.index.IndexSlice
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                    mine.pick.c_tilde { «end» := pingo.names.HASH }
                let b1 ←
                  core.cmp.PartialEq.ne.trait_default
                    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2
                    s3
                if b1
                then
                  let v6 := index_mut_back v4
                  ok (core.result.Result.Err pingo.Abort.Refused,
                    {
                      self
                        with
                        stage :=
                          (dealt.session.Stage.Ready
                            { pool1 with ahead := v6 }
                            ready)
                    })
                else
                  let i1 ← key.dealt.Key.party key1
                  let i2 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) val3 i1
                  if i2 != mine.sent
                  then
                    let v6 := index_mut_back v4
                    ok (core.result.Result.Err pingo.Abort.Refused,
                      {
                        self
                          with
                          stage :=
                            (dealt.session.Stage.Ready
                              { pool1 with ahead := v6 }
                              ready)
                      })
                  else
                    let v6 := deref_mut_back s1
                    let (r9, call, r10) ←
                      dealt.session.block.read_proofs key1 self.layout
                        pool1.pid mine
                        {
                          b,
                          scores := val3,
                          proofs := v,
                          parts := v1,
                          ahead := v6,
                          delta := z,
                          blinds := z1
                        } r8
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let r11 ← pingo.wire.Reader.done r10
                      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                      match cf5 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let i3 ← b * self.layout.attempts
                        let i4 ← i3 + val1
                        let i5 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.U16)
                            pool1.passed.coins.masked i4
                        let s4 := alloc.vec.Vec.deref call.scores
                        let b2 ← dealt.names.passes g i5 s4
                        if b2
                        then
                          let i6 ← 4#usize + pingo.names.HASH
                          let i7 ← 2#usize * g1.d.row.t
                          let i8 ← i6 + i7
                          let s5 ←
                            core.slice.index.Slice.index
                              (core.slice.index.SliceIndexRangeUsizeSlice
                              Std.U8) request { start := 2#usize, «end» := i8 }
                          let s6 := alloc.vec.Vec.deref call.proofs
                          let (vw, weights) ← dealt.names.view mine.ct s5 s6
                          let (e, weights1) ← dealt.fp.Ext.draw weights
                          let (e1, _) ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (Pair.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                              (zeroize.Zeroize.Blanket
                              dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))
                              ready.values
                          let first ←
                            dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e e1
                          let (b3, weights2) ← dealt.gf.Big.draw weights1
                          let (_, b4) ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (Pair.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                              (zeroize.Zeroize.Blanket
                              dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))
                              ready.values
                          let b5 ← dealt.gf.Big.times b3 b4
                          let (_, deref_mut_back1) ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                              (Pair.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                              (zeroize.Zeroize.Blanket
                              dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes))
                              call.delta
                          let v7 := index_mut_back v4
                          let z2 := deref_mut_back1 (first, b5)
                          let (r12, call1, _) ←
                            dealt.session.block.add_proofs key1 self.layout
                              ({ pool1 with ahead := v7 }, ready) mine
                              { call with delta := z2 } weights2
                          let cf6 ←
                            core.result.Result.Insts.CoreOpsTry.branch r12
                          match cf6 with
                          | core.ops.control_flow.ControlFlow.Continue _ =>
                            let parts ←
                              dealt.session.block.toward key1 vw call1
                            let v8 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (Pair.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                                (zeroize.Zeroize.Blanket
                                dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
                                parts
                            let i9 := alloc.vec.Vec.len v8
                            let i10 ← dealt.session.TOWARD
                            let i11 ← i10 * i9
                            let i12 ← pingo.names.RESPONSE
                            let i13 ← i11 + i12
                            let out := alloc.vec.Vec.with_capacity Std.U8 i13
                            let v9 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (Pair.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
                                (zeroize.Zeroize.Blanket
                                dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)))
                                parts
                            let i14 := alloc.vec.Vec.len v9
                            let out1 ←
                              dealt.session.block.Pool.answer_loop
                                { start := 0#usize, «end» := i14 } parts out
                            let out2 ←
                              dealt.session.block.respond key1 mine vw out1
                            let pool2 ←
                              dealt.session.forget { pool1 with ahead := v7 }
                                self.layout b
                            ok (core.result.Result.Ok out2,
                              {
                                self
                                  with
                                  stage :=
                                    (dealt.session.Stage.Ready pool2 ready)
                              })
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r13 ←
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                                pingo.Abort) residual
                            ok (r13,
                              {
                                self
                                  with
                                  stage :=
                                    (dealt.session.Stage.Ready
                                      { pool1 with ahead := v7 }
                                      ready)
                              })
                        else
                          let v7 := index_mut_back v4
                          ok (core.result.Result.Err pingo.Abort.Refused,
                            {
                              self
                                with
                                stage :=
                                  (dealt.session.Stage.Ready
                                    { pool1 with ahead := v7 }
                                    ready)
                            })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r12 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            pingo.Abort) residual
                        let v7 := index_mut_back v4
                        ok (r12,
                          {
                            self
                              with
                              stage :=
                                (dealt.session.Stage.Ready
                                  { pool1 with ahead := v7 }
                                  ready)
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r11 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          pingo.Abort) residual
                      let v7 := index_mut_back v4
                      ok (r11,
                        {
                          self
                            with
                            stage :=
                              (dealt.session.Stage.Ready
                                { pool1 with ahead := v7 }
                                ready)
                        })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r9,
                { self with stage := (dealt.session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r7,
              { self with stage := (dealt.session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r5,
            { self with stage := (dealt.session.Stage.Ready pool1 ready) })
      | dealt.session.block.Block.Used =>
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := (dealt.session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := (dealt.session.Stage.Ready pool1 ready) })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

end glaze_helped
