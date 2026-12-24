-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealtCalls.Types
import Rust.PingoHelpedDealtCalls.Models
import Rust.Pingo.Models
import Rust.PingoHelpedDealtCalls.Funs.KeyDealt
import Rust.Std.Extra.SliceVecNe
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Dealing]

/-- [glaze_helped::dealt::session::draws]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.draws
  (key1 : key.dealt.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (step : Std.U8) (fresh : Array Std.U8 32#usize) :
  Result glaze.draw.Draw
  := do
  let i ← key.dealt.Key.party key1
  let (own, _) ← dealt.groups.Groups.pair key1.groups i
  let party ← key.dealt.Key.party key1
  let s ← lift (Array.to_slice own)
  let s1 ← lift (Array.to_slice pid)
  let a ← pingo.hash.number b
  let s2 ← lift (Array.to_slice a)
  let a1 ← pingo.hash.number party
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s5 ← lift (Array.to_slice fresh)
  let s6 ← lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, s3, s4, s5 ]))
  glaze.draw.Draw.new (Rust.toStr "pingo/draw") s6

/-- [glaze_helped::dealt::session::fix]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.fix_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : glaze.draw.Draw)
  (fixed : alloc.vec.Vec dealt.attempt.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec dealt.attempt.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize)))) ((alloc.vec.Vec dealt.attempt.Fixed) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fixed, salts))
  | some _ =>
    let (f, r1) ← dealt.attempt.fix r
    let fixed1 ← alloc.vec.Vec.push fixed f
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        salts
    let (a, r2) ← glaze.draw.Draw.key r1
    let v1 ← alloc.vec.Vec.push v a
    let salts1 := deref_mut_back v1
    ok (cont (iter1, r2, fixed1, salts1))

/-- [glaze_helped::dealt::session::fix]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.fix_loop
  (iter : core.ops.range.Range Std.Usize) (r : glaze.draw.Draw)
  (fixed : alloc.vec.Vec dealt.attempt.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result ((alloc.vec.Vec dealt.attempt.Fixed) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, r1, fixed1, salts1) => dealt.session.fix_loop.body iter1 r1
      fixed1 salts1)
    (iter, r, fixed, salts)

/-- [glaze_helped::dealt::session::fix]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.fix
  (key1 : key.dealt.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (seed : Array Std.U8 32#usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec dealt.attempt.Fixed) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  let r ← dealt.session.draws key1 pid b 4#u8 seed
  let fixed := alloc.vec.Vec.with_capacity dealt.attempt.Fixed count
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) count
  let salts ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  dealt.session.fix_loop { start := 0#usize, «end» := count } r fixed salts

/-- [glaze_helped::dealt::session::first_twin]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.first_twin
  (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← pingo.engine.Layout.count layout
  pingo.params.SCORE_BITS * i

/-- [glaze_helped::dealt::session::read_dealt]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.read_dealt
  (deal : dealt.deal.Deal) (len : Std.Usize) (me : Std.Usize)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    pingo.Abort) × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.take r len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let common ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i ← dealt.deal.Deal.part_len deal me
    let (r3, r4) ← pingo.wire.Reader.take r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
      ok (core.result.Result.Ok (common, v), r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame pingo.Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::dealt::session::digest_at]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.digest_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [glaze_helped::dealt::session::TOWARD]
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.session.TOWARD : Result Std.Usize :=
  dealt.fp.EXT_BYTES + dealt.gf.BYTES

/-- [glaze_helped::dealt::session::forget]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.forget_loop.body
  (b : Std.Usize) (each : Std.Usize) (twins : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    dealt.fp.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some p =>
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v p
    let i ← each * b
    let i1 ← b + 1#usize
    let i2 ← each * i1
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v2 { start := i, «end» := i2 }
    let s1 ←
      Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s
    let v3 := index_mut_back1 s1
    let v4 := index_mut_back v3
    let (v5, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v4 p
    let i3 ← twins + pingo.params.SCORE_BITS
    let (s2, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v5 { start := twins, «end» := i3 }
    let s3 ←
      Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s2
    let (v6, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec dealt.fp.Fp)) v1 p
    let i4 ← pingo.params.SCORE_BITS * b
    let i5 ← pingo.params.KAPPA + i4
    let i6 ← b + 1#usize
    let i7 ← pingo.params.SCORE_BITS * i6
    let i8 ← pingo.params.KAPPA + i7
    let (s4, index_mut_back5) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        dealt.fp.Fp) v6 { start := i5, «end» := i8 }
    let s5 ←
      Slice.Insts.ZeroizeZeroize.zeroize
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes s4
    let v7 := index_mut_back5 s5
    let v8 := index_mut_back4 v7
    let v9 := index_mut_back3 s3
    let v10 := index_mut_back2 v9
    ok (cont (iter1, v10, v8))

/-- [glaze_helped::dealt::session::forget]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.forget_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp)) (b : Std.Usize)
  (each : Std.Usize) (twins : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec dealt.fp.Fp)))
  := do
  loop
    (fun (iter1, v2, v3) => dealt.session.forget_loop.body b each twins iter1
      v2 v3)
    (iter, v, v1)

/-- [glaze_helped::dealt::session::forget]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.forget
  (pool : dealt.session.Rooted) (layout : pingo.engine.Layout) (b : Std.Usize)
  :
  Result dealt.session.Rooted
  := do
  let each ← pingo.params.SCORE_BITS * layout.attempts
  let i ← dealt.session.first_twin layout
  let i1 ← pingo.params.SCORE_BITS * b
  let twins ← i + i1
  let i2 ← each * b
  let i3 ← b + 1#usize
  let i4 ← each * i3
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      pool.passed.own { start := i2, «end» := i4 }
  let s1 ← Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s
  let v := index_mut_back s1
  let i5 ← twins + pingo.params.SCORE_BITS
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      v { start := twins, «end» := i5 }
  let s3 ←
    Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s2
  let i6 := alloc.vec.Vec.len pool.pooled
  let v1 := index_mut_back1 s3
  let (v2, v3) ←
    dealt.session.forget_loop { start := 0#usize, «end» := i6 }
      pool.passed.points pool.pooled b each twins
  ok
    {
      pool
        with
        passed := { pool.passed with own := v1, points := v2 }, pooled := v3
    }

/-- [glaze_helped::dealt::session::{impl zeroize::Zeroize for glaze_helped::dealt::session::block::Block}::zeroize]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.block.Block.Insts.ZeroizeZeroize.zeroize
  (self : dealt.session.block.Block) : Result dealt.session.block.Block := do
  ok dealt.session.block.Block.Used

/-- Trait implementation: [glaze_helped::dealt::session::{impl zeroize::Zeroize for glaze_helped::dealt::session::block::Block}]
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.session.block.Block.Insts.ZeroizeZeroize : zeroize.Zeroize
  dealt.session.block.Block := {
  zeroize := dealt.session.block.Block.Insts.ZeroizeZeroize.zeroize
}

/-- [glaze_helped::dealt::session::{impl core::ops::drop::Drop for glaze_helped::dealt::session::Rooted}::drop]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Rooted.Insts.CoreOpsDropDrop.drop
  (self : dealt.session.Rooted) : Result dealt.session.Rooted := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) self.pooled
  let v1 ← alloc.vec.Vec.clear Global self.blocks
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      dealt.session.block.Block.Insts.ZeroizeZeroize v1
  ok { self with blocks := v2, pooled := v }

/-- Trait implementation: [glaze_helped::dealt::session::{impl core::ops::drop::Drop for glaze_helped::dealt::session::Rooted}]
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.session.Rooted.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  dealt.session.Rooted := {
  drop := dealt.session.Rooted.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_helped::dealt::session::pool_draws]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.pool_draws
  (key1 : key.dealt.Key) (pid : Array Std.U8 64#usize) (step : Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result glaze.draw.Draw
  := do
  let i ← key.dealt.Key.party key1
  let (own, _) ← dealt.groups.Groups.pair key1.groups i
  let party ← key.dealt.Key.party key1
  let s ← lift (Array.to_slice own)
  let s1 ← lift (Array.to_slice pid)
  let a ← pingo.hash.number party
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s4 ← lift (Array.to_slice fresh)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  glaze.draw.Draw.new (Rust.toStr "pingo/draw") s5

/-- [glaze_helped::dealt::session::parts]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.parts
  (key1 : key.dealt.Key) : Result dealt.engine.Parts := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  ok { d := g.d, keys := key1.groups }

/-- [glaze_helped::dealt::session::pooled_bytes]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.pooled_bytes
  (layout : pingo.engine.Layout) (common : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← 64#usize * layout.blocks
  let i1 ← i + 64#usize
  let i2 := Slice.len common
  let i3 ← i2 - 64#usize
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) common { start := i1, «end» := i3 }

/-- [glaze_helped::dealt::session::unmask]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.unmask_loop.body
  (masked : Slice dealt.fp.Fp) (masks : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp)) (alloc.vec.Vec dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize masked i
    let f1 ← Slice.index_usize masks i
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::unmask]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.unmask_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice dealt.fp.Fp)
  (masks : Slice dealt.fp.Fp) (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  loop
    (fun (iter1, out1) => dealt.session.unmask_loop.body masked masks iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::session::unmask]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.unmask
  (masked : Slice dealt.fp.Fp) (masks : Slice dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  let i := Slice.len masked
  let out := alloc.vec.Vec.with_capacity dealt.fp.Fp i
  let i1 := Slice.len masked
  dealt.session.unmask_loop { start := 0#usize, «end» := i1 } masked masks out

/-- [glaze_helped::dealt::session::points]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.points
  (key1 : key.dealt.Key) (deal : dealt.deal.Deal)
  (root : Array Std.U8 64#usize) (part : Slice Std.U8) :
  Result (core.result.Result dealt.deal.Points pingo.Abort)
  := do
  let d ← dealt.deal.Deal.drafts deal key1.groups
  dealt.deal.Deal.points deal d root part

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::name]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.name
  (key1 : alloc.sync.Arc key.dealt.Key) (request : Slice Std.U8)
  (most : pingo.engine.Layout) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (dealt.session.Pool × (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new request
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k.group
  let i ← 2#usize * g.d.row.t
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, r4) ← pingo.wire.Reader.number r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r5, r6) ← pingo.wire.Reader.number r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r7 ← pingo.wire.Reader.done r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let count ← val * val1
          let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
          let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k1.group
          let v ← dealt.names.request g1 { blocks := val, attempts := val1 }
          let b ←
            Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global
              core.cmp.PartialEqU8 request v
          if b
          then ok (core.result.Result.Err pingo.Abort.Refused)
          else
            if count = 0#usize
            then ok (core.result.Result.Err pingo.Abort.Refused)
            else
              let i1 ← pingo.params.MOST_ATTEMPTS
              if count > i1
              then ok (core.result.Result.Err pingo.Abort.Refused)
              else
                if val > most.blocks
                then ok (core.result.Result.Err pingo.Abort.Refused)
                else
                  if val1 > most.attempts
                  then ok (core.result.Result.Err pingo.Abort.Refused)
                  else
                    let s ← lift (Array.to_slice fresh)
                    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
                    let a ← pingo.hash.bytes 32#usize (Rust.toStr "pingo/fresh") s1
                    let fresh1 ←
                      ct.open (Array.Insts.CoreMarkerCopy 32#usize
                        core.marker.CopyU8) a
                    let v1 ←
                      alloc.slice.Slice.to_vec core.clone.CloneU8 request
                    let s2 ← lift (Array.to_slice fresh1)
                    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                    ok (core.result.Result.Ok
                      ({
                         key := key1,
                         layout := { blocks := val, attempts := val1 },
                         stage := (dealt.session.Stage.Named v1 fresh1)
                       }, v2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (dealt.session.Pool × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (dealt.session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (dealt.session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (dealt.session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::listed]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.listed
  (self : dealt.session.Pool) (list : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage dealt.session.Stage.Ended
  match s with
  | dealt.session.Stage.Named request fresh =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let i ← key.dealt.Key.party k
    let «at» ← 32#usize * i
    let i1 := Slice.len list
    let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k1.group
    let i2 ← 32#usize * g.d.row.t
    if i1 != i2
    then
      ok (core.result.Result.Err pingo.Abort.Malformed,
        { self with stage := s1 })
    else
      let i3 ← «at» + 32#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list
          { start := «at», «end» := i3 }
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) fresh ()
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s2 s3
      if b
      then
        ok (core.result.Result.Err pingo.Abort.Refused,
          { self with stage := s1 })
      else
        let k2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
        let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k2.group
        let s4 := alloc.vec.Vec.deref request
        let a ← pingo.names.pool g1.kid s4 list
        ok (core.result.Result.Ok a, { self with stage := s1 })
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ready _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::start]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.start
  (self : dealt.session.Pool) (list : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let (r, self1) ← dealt.session.Pool.listed self list
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.key
    let p ← dealt.session.parts k
    let (engine, out) ← dealt.engine.Engine.start p val self1.layout
    ok (core.result.Result.Ok out,
      { self1 with stage := (dealt.session.Stage.Coins val engine) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::roots_due]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.roots_due
  (self : dealt.session.Pool) : Result Bool := do
  match self.stage with
  | dealt.session.Stage.Named _ _ => ok false
  | dealt.session.Stage.Coins _ engine =>
    let b ← dealt.engine.Engine.at_last engine
    if b
    then ok true
    else ok false
  | dealt.session.Stage.Rooted _ _ => ok false
  | dealt.session.Stage.Tossed _ _ => ok false
  | dealt.session.Stage.Linked _ _ => ok false
  | dealt.session.Stage.Ready _ _ => ok false
  | dealt.session.Stage.Ended => ok false

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::coins]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.coins
  (self : dealt.session.Pool) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage dealt.session.Stage.Ended
  match s with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Coins pid engine =>
    let b ← dealt.engine.Engine.at_last engine
    if b
    then
      ok (core.result.Result.Err pingo.Abort.Refused,
        { self with stage := s1 })
    else
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let d ← dealt.session.pool_draws k pid 11#u8 fresh
      let (a, _) ← glaze.draw.Draw.key d
      let note ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let p ← dealt.session.parts k1
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) note
      let r ← dealt.engine.Engine.step engine p reply a1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | dealt.engine.Next.Send engine1 out =>
          ok (core.result.Result.Ok out,
            { self with stage := (dealt.session.Stage.Coins pid engine1) })
        | dealt.engine.Next.Pass _ =>
          ok (core.result.Result.Err pingo.Abort.Refused,
            { self with stage := s1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r1, { self with stage := s1 })
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ready _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::root]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.root_loop.body
  («name» : alloc.vec.Vec Std.U8) (made : dealt.deal.Made)
  (fixed : alloc.vec.Vec dealt.attempt.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (dealt.deal.Made × (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (made, leaves))
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        dealt.attempt.Fixed) fixed k
    let s := alloc.vec.Vec.deref made.zero
    let masked ← dealt.relation.masked_leaf f s
    let s1 := alloc.vec.Vec.deref «name»
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        salts
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v k
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) masked
    let s2 := alloc.vec.Vec.deref v1
    let a1 ← dealt.names.leaf s1 k a s2
    let leaves1 ← alloc.vec.Vec.push leaves a1
    ok (cont (iter1, leaves1))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::root]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.root_loop
  (iter : core.ops.range.Range Std.Usize) («name» : alloc.vec.Vec Std.U8)
  (made : dealt.deal.Made) (fixed : alloc.vec.Vec dealt.attempt.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (dealt.deal.Made × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, leaves1) => dealt.session.Pool.root_loop.body «name» made
      fixed salts iter1 leaves1)
    (iter, leaves)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::root]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.root
  (self : dealt.session.Pool) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (fresh : Array Std.U8 32#usize) (out : alloc.vec.Vec Std.U8) :
  Result (dealt.session.block.Block × (alloc.vec.Vec Std.U8))
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let me ← key.dealt.Key.party k
  let s ← lift (Array.to_slice (Array.make 2#usize [ b, me ]))
  let «name» ← pingo.names.input pid s
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let d ← dealt.names.block_deal g pid b me
  let made ← dealt.deal.Deal.make d key1.groups
  let d1 ← dealt.session.draws key1 pid b 3#u8 fresh
  let (a, _) ← glaze.draw.Draw.key d1
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let (fixed, salts) ← dealt.session.fix key1 pid b a1 self.layout.attempts
  let leaves :=
    alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) self.layout.attempts
  let (made1, leaves1) ←
    dealt.session.Pool.root_loop
      { start := 0#usize, «end» := self.layout.attempts } «name» made fixed
      salts leaves
  let s1 := alloc.vec.Vec.deref leaves1
  ct.open_slice (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) s1
  let s2 := alloc.vec.Vec.deref «name»
  let s3 := alloc.vec.Vec.deref leaves1
  let nodes ← pingo.tree.build s2 s3
  let s4 := alloc.vec.Vec.deref «name»
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) nodes 1#usize
  let a3 ← dealt.names.block_root s4 a2 made1.root
  let a4 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a3
  let s5 ← lift (Array.to_slice a4)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
  ok (dealt.session.block.Block.Rooted { seed := z, made := made1, nodes },
    out1)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::twins]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.twins
  (self : dealt.session.Pool) (bits : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bits
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::mask_pool]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.mask_pool_loop0.body
  (v : alloc.vec.Vec dealt.fp.Fp)
  (kappa : zeroize.Zeroizing (Array Std.I64 128#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp)) (alloc.vec.Vec dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kappa
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let f ← dealt.fp.Fp.signed i2
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp) v
        i
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::mask_pool]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.mask_pool_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Fp)
  (kappa : zeroize.Zeroizing (Array Std.I64 128#usize))
  (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  loop
    (fun (iter1, out1) => dealt.session.Pool.mask_pool_loop0.body v kappa iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::mask_pool]: loop body 1:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.mask_pool_loop1.body
  (v : alloc.vec.Vec dealt.fp.Fp)
  (bits : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp)) (alloc.vec.Vec dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← dealt.fp.Fp.small i2
    let i3 ← pingo.params.KAPPA + i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp) v
        i3
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::mask_pool]: loop 1:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.mask_pool_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Fp)
  (bits : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  loop
    (fun (iter1, out1) => dealt.session.Pool.mask_pool_loop1.body v bits iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::mask_pool]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.mask_pool
  (self : dealt.session.Pool) (passed : dealt.engine.Passed)
  (made : dealt.deal.Made) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let a ← key.Turn.kappa_half k.turn
  let kappa ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let «from» ← dealt.session.first_twin self.layout
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      passed.own { start := «from» }
  let bits ← dealt.session.Pool.twins self s
  let i := alloc.vec.Vec.len made.zero
  let out := alloc.vec.Vec.with_capacity dealt.fp.Fp i
  let out1 ←
    dealt.session.Pool.mask_pool_loop0
      { start := 0#usize, «end» := pingo.params.KAPPA } made.zero kappa out
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bits
  let i1 := alloc.vec.Vec.len v
  let out2 ←
    dealt.session.Pool.mask_pool_loop1 { start := 0#usize, «end» := i1 }
      made.zero bits out1
  let s1 := alloc.vec.Vec.deref out2
  ct.open_slice dealt.fp.Fp.Insts.CoreMarkerCopy s1
  ok out2

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.plant_loop0.body
  (a : alloc.sync.Arc key.dealt.Key) (i : Std.Usize) (i1 : Std.Usize)
  (s : dealt.session.Stage) (pid : Array Std.U8 64#usize)
  (fresh : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (blocks : alloc.vec.Vec dealt.session.block.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec dealt.session.block.Block)) ((alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec dealt.session.block.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, blocks))
  | some b =>
    let (b1, out1) ←
      dealt.session.Pool.root
        { key := a, layout := { blocks := i, attempts := i1 }, stage := s } pid
        b fresh out
    let blocks1 ← alloc.vec.Vec.push blocks b1
    ok (cont (iter1, out1, blocks1))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.plant_loop0
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.dealt.Key)
  (i : Std.Usize) (i1 : Std.Usize) (s : dealt.session.Stage)
  (pid : Array Std.U8 64#usize) (fresh : Array Std.U8 32#usize)
  (out : alloc.vec.Vec Std.U8)
  (blocks : alloc.vec.Vec dealt.session.block.Block) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec dealt.session.block.Block))
  := do
  loop
    (fun (iter1, out1, blocks1) => dealt.session.Pool.plant_loop0.body a i i1 s
      pid fresh iter1 out1 blocks1)
    (iter, out, blocks)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]: loop body 1:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.plant_loop1.body
  (masked : alloc.vec.Vec dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
        masked i
    let out1 ← dealt.fp.Fp.encode f out
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]: loop 1:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.plant_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (masked : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.session.Pool.plant_loop1.body masked iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]: loop body 2:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.plant_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (ahead1 : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec dealt.deal.Drafts))) (alloc.vec.Vec (alloc.vec.Vec
    dealt.deal.Drafts)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ahead1)
  | some _ =>
    let ahead2 ←
      alloc.vec.Vec.push ahead1 (alloc.vec.Vec.new dealt.deal.Drafts)
    ok (cont (iter1, ahead2))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]: loop 2:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.plant_loop2
  (iter : core.ops.range.Range Std.Usize)
  (ahead1 : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)) :
  Result (alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts))
  := do
  loop
    (fun (iter1, ahead2) => dealt.session.Pool.plant_loop2.body iter1 ahead2)
    (iter, ahead1)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::plant]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.plant
  (self : dealt.session.Pool) (pid : Array Std.U8 64#usize)
  (passed : dealt.engine.Passed) (fresh : Array Std.U8 32#usize)
  (opening : Array Std.U8 32#usize) :
  Result ((alloc.vec.Vec Std.U8) × dealt.session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let me ← key.dealt.Key.party k
  let d ← dealt.session.pool_draws key1 pid 10#u8 opening
  let (a, _) ← glaze.draw.Draw.key d
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let blocks :=
    alloc.vec.Vec.with_capacity dealt.session.block.Block self.layout.blocks
  let (out, blocks1) ←
    dealt.session.Pool.plant_loop0
      { start := 0#usize, «end» := self.layout.blocks } self.key
      self.layout.blocks self.layout.attempts self.stage pid fresh
      (alloc.vec.Vec.new Std.U8) blocks
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let d1 ← dealt.names.pool_deal g pid self.layout me
  let made ← dealt.deal.Deal.make d1 key1.groups
  let masked ← dealt.session.Pool.mask_pool self passed made
  let s ← lift (Array.to_slice made.root)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i := alloc.vec.Vec.len masked
  let out2 ←
    dealt.session.Pool.plant_loop1 { start := 0#usize, «end» := i } out1 masked
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let a2 ← dealt.names.sealed pid me s1
  let a3 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a2
  let s2 ← lift (Array.to_slice a3)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 := alloc.vec.Vec.deref out3
  ct.open_slice core.marker.CopyU8 s3
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out3
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s4 := alloc.vec.Vec.deref masked
  let s5 := alloc.vec.Vec.deref made.own
  let v1 ← dealt.session.unmask s4 s5
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array (alloc.vec.Vec
      dealt.fp.Fp) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let s6 := alloc.vec.Vec.deref made.listing
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s6
  let ahead1 :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec dealt.deal.Drafts)
      self.layout.blocks
  let ahead2 ←
    dealt.session.Pool.plant_loop2
      { start := 0#usize, «end» := self.layout.blocks } ahead1
  ok (out4,
    {
      self
        with
        stage :=
          (dealt.session.Stage.Rooted
            {
              pid,
              passed,
              blocks := blocks1,
              common := ret,
              pooled := ret1,
              ahead := ahead2
            }
            z)
    })

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::roots]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.roots
  (self : dealt.session.Pool) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) (opening : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage dealt.session.Stage.Ended
  match s with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Coins pid engine =>
    let b ← dealt.engine.Engine.at_last engine
    if b
    then
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let p ← dealt.session.parts k
      let a := Array.repeat 32#usize 0#u8
      let r ← dealt.engine.Engine.step engine p reply a
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | dealt.engine.Next.Send _ _ =>
          ok (core.result.Result.Err pingo.Abort.Refused,
            { self with stage := s1 })
        | dealt.engine.Next.Pass passed =>
          let (v, self1) ←
            dealt.session.Pool.plant { self with stage := s1 } pid passed fresh
              opening
          ok (core.result.Result.Ok v, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r1, { self with stage := s1 })
    else
      ok (core.result.Result.Err pingo.Abort.Refused,
        { self with stage := s1 })
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ready _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::dealt::session::read_root]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.read_root
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (pool : dealt.session.Rooted) (p : Std.Usize) (r : pingo.wire.Reader) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.Rooted ×
    pingo.wire.Reader)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let deal ← dealt.names.pool_deal g pool.pid layout p
  let i ← dealt.names.rooted_len layout
  let i1 ← key.dealt.Key.party key1
  let (r1, r2) ← dealt.session.read_dealt deal i i1 r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (common, part) := val
    let s := alloc.vec.Vec.deref common
    let s1 ← dealt.session.pooled_bytes layout s
    let i2 ← dealt.names.pooled layout
    let r3 ← dealt.names.residues s1 i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 := alloc.vec.Vec.deref common
      let i3 ← 64#usize * layout.blocks
      let a ← dealt.session.digest_at s2 i3
      let s3 := alloc.vec.Vec.deref part
      let r4 ← dealt.session.points key1 deal a s3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s4 := alloc.vec.Vec.deref val1
        let s5 := alloc.vec.Vec.deref val2.residues
        let v ← dealt.session.unmask s4 s5
        let v1 ← alloc.vec.Vec.push pool.pooled v
        let v2 ← alloc.vec.Vec.push pool.common common
        ok (core.result.Result.Ok (), { pool with common := v2, pooled := v1 },
          r2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r5, pool, r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r4, pool, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, pool, r2)

/-- [glaze_helped::dealt::session::read_roots]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.read_roots_loop.body
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (layout : pingo.engine.Layout)
  (mine : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pool : dealt.session.Rooted) (r : pingo.wire.Reader)
  (points : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.session.Rooted
    × pingo.wire.Reader × (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)))
    ((core.result.Result Unit pingo.Abort) × dealt.session.Rooted ×
    pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), pool, r))
  | some p =>
    let i ←
      key.dealt.Key.party
        { group := a, steering := t, groups := g, turn := t1 }
    if p = i
    then
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 mine
      let v1 ← alloc.vec.Vec.push pool.common v
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) points
      let (v3, v4) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault dealt.fp.Fp) v2
      let v5 ← alloc.vec.Vec.push pool.pooled v3
      let points1 := deref_mut_back v4
      ok (cont (iter1, { pool with common := v1, pooled := v5 }, r, points1))
    else
      let (r1, pool1, r2) ←
        dealt.session.read_root
          { group := a, steering := t, groups := g, turn := t1 } layout pool p
          r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (cont (iter1, pool1, r2, points))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (done (r3, pool1, r2))

/-- [glaze_helped::dealt::session::read_roots]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.read_roots_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (t : glaze.steer.Table) (g : dealt.groups.Groups) (t1 : key.Turn)
  (layout : pingo.engine.Layout) (pool : dealt.session.Rooted)
  (r : pingo.wire.Reader) (mine : alloc.vec.Vec Std.U8)
  (points : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.Rooted ×
    pingo.wire.Reader)
  := do
  loop
    (fun (iter1, pool1, r1, points1) => dealt.session.read_roots_loop.body a t
      g t1 layout mine iter1 pool1 r1 points1)
    (iter, pool, r, points)

/-- [glaze_helped::dealt::session::read_roots]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.read_roots
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (pool : dealt.session.Rooted) (r : pingo.wire.Reader) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.Rooted ×
    pingo.wire.Reader)
  := do
  let (mine, v) ← alloc.vec.Vec.remove Global pool.common 0#usize
  let (v1, v2) ← alloc.vec.Vec.remove Global pool.pooled 0#usize
  let points ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  dealt.session.read_roots_loop { start := 0#usize, «end» := g.d.row.t }
    key1.group key1.steering key1.groups key1.turn layout
    { pool with common := v, pooled := v2 } r mine points

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::toss]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.toss
  (self : dealt.session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage dealt.session.Stage.Ended
  match s with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Rooted pool opening =>
    let r ← pingo.wire.Reader.new request
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let (r1, pool1, r2) ← dealt.session.read_roots k self.layout pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r3 ← pingo.wire.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref pool1.common
        let lst ← pingo.names.list pool1.pid s2
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) opening
        let s3 ← lift (Array.to_slice a)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        ok (core.result.Result.Ok v,
          { self with stage := (dealt.session.Stage.Tossed pool1 lst) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r4, { self with stage := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := s1 })
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ready _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::dealt::session::opened]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.opened_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (openings : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some p =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v p
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v p
    let i := alloc.vec.Vec.len v2
    let i1 ← i - 64#usize
    let listed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i1 }
    let i2 ← 32#usize * p
    let i3 ← 32#usize * p
    let i4 ← i3 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) openings { start := i2, «end» := i4 }
    let a1 ← dealt.names.sealed a p s
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) listed ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    ok (cont (iter1, fine && b))

/-- [glaze_helped::dealt::session::opened]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.opened_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (openings : Slice Std.U8)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => dealt.session.opened_loop.body a v openings iter1
      fine1)
    (iter, fine)

/-- [glaze_helped::dealt::session::opened]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.opened
  (pool : dealt.session.Rooted) (openings : Slice Std.U8) : Result Bool := do
  let i := alloc.vec.Vec.len pool.common
  dealt.session.opened_loop { start := 0#usize, «end» := i } pool.pid
    pool.common openings true

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::link]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.link
  (self : dealt.session.Pool) (openings : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage dealt.session.Stage.Ended
  match s with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Tossed pool lst =>
    let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let me ← key.dealt.Key.party k
    let i := Slice.len openings
    let i1 := alloc.vec.Vec.len pool.common
    let i2 ← 32#usize * i1
    if i != i2
    then
      ok (core.result.Result.Err pingo.Abort.Malformed,
        { self with stage := s1 })
    else
      let b ← dealt.session.opened pool openings
      if b
      then
        let tr ← dealt.names.turn lst pool.passed.coins openings
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let d ← dealt.names.link_deal g pool.pid self.layout me
        let made ← dealt.deal.Deal.make d key1.groups
        let draw ← dealt.session.pool_draws key1 pool.pid 9#u8 fresh
        let a ← key.Turn.kappa_half key1.turn
        let kappa ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
            (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) pool.common me
        let s2 := alloc.vec.Vec.deref v
        let sent ← dealt.session.pooled_bytes self.layout s2
        let i3 ← dealt.session.first_twin self.layout
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) pool.passed.own { start := i3 }
        let bits ← dealt.session.Pool.twins { self with stage := s1 } s3
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) kappa
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) bits
        let s4 := alloc.vec.Vec.deref v1
        let s5 := alloc.vec.Vec.deref made.zero
        let (r, _) ←
          dealt.link.prove { tr, party := me, root := made.root, pool := sent }
            a1 s4 s5 draw
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s6 ← lift (Array.to_slice made.root)
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
          let s7 := alloc.vec.Vec.deref val
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
          let s8 := alloc.vec.Vec.deref out1
          ct.open_slice core.marker.CopyU8 s8
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 out1
          let v3 ←
            alloc.vec.CloneVec.clone dealt.fp.Fp.Insts.CoreCloneClone made.own
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket
              dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v3
          let s9 := alloc.vec.Vec.deref made.listing
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s9
          ok (core.result.Result.Ok out2,
            {
              self
                with
                stage :=
                  (dealt.session.Stage.Linked
                    pool
                    { tr, message := v2, points := z })
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r1, { self with stage := s1 })
      else
        ok (core.result.Result.Err pingo.Abort.Test, { self with stage := s1 })
  | dealt.session.Stage.Linked _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ready _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::dealt::session::link_point]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.link_point
  (s : dealt.session.Pool) (pool : dealt.session.Rooted)
  (kept : dealt.session.Linked) (p : Std.Usize) (link : Slice Std.U8)
  (part : Slice Std.U8) (body : dealt.link.Body) :
  Result (core.result.Result dealt.fp.Ext pingo.Abort)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global s.key
  let root ← dealt.session.digest_at link 0#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) pool.common p
  let s1 := alloc.vec.Vec.deref v
  let sent ← dealt.session.pooled_bytes s.layout s1
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      dealt.fp.Fp)) pool.pooled p
  let kappa ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      dealt.fp.Fp) v1 { «end» := pingo.params.KAPPA }
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      dealt.fp.Fp)) pool.pooled p
  let bits ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      dealt.fp.Fp) v2 { start := pingo.params.KAPPA }
  let i ← key.dealt.Key.party key1
  if p = i
  then
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) kept.points
    let s2 := alloc.vec.Vec.deref v3
    let e ←
      dealt.link.point { tr := kept.tr, party := p, root, pool := sent } body
        s2 kappa bits
    ok (core.result.Result.Ok e)
  else
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let d ← dealt.names.link_deal g pool.pid s.layout p
    let r ← dealt.session.points key1 d root part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val.residues
      let e ←
        dealt.link.point { tr := kept.tr, party := p, root, pool := sent } body
          s2 kappa bits
      ok (core.result.Result.Ok e)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dealt.fp.Ext (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::session::weigh_links]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.weigh_links_loop.body
  (s : dealt.session.Pool) (pool : dealt.session.Rooted)
  (kept : dealt.session.Linked) (links : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (value : dealt.fp.Ext) (bodies : alloc.vec.Vec dealt.link.Body) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    dealt.fp.Ext × (alloc.vec.Vec dealt.link.Body)) ((core.result.Result Unit
    pingo.Abort) × mldsa.keccak.Stream × dealt.fp.Ext × (alloc.vec.Vec
    dealt.link.Body)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), weights, value, bodies))
  | some p =>
    let i ← dealt.names.twins s.layout
    let v ← Slice.index_usize links p
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 64#usize }
    let r ← dealt.link.read i s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (e, weights1) ← dealt.fp.Ext.draw weights
      let v1 ← Slice.index_usize links p
      let s2 := alloc.vec.Vec.deref v1
      let v2 ← Slice.index_usize parts p
      let s3 := alloc.vec.Vec.deref v2
      let r1 ← dealt.session.link_point s pool kept p s2 s3 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let e1 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e val1
        let value1 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add value e1
        let bodies1 ← alloc.vec.Vec.push bodies val
        ok (cont (iter1, weights1, value1, bodies1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (done (r2, weights1, value, bodies))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, weights, value, bodies))

/-- [glaze_helped::dealt::session::weigh_links]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.weigh_links_loop
  (iter : core.ops.range.Range Std.Usize) (s : dealt.session.Pool)
  (pool : dealt.session.Rooted) (kept : dealt.session.Linked)
  (weights : mldsa.keccak.Stream) (value : dealt.fp.Ext)
  (bodies : alloc.vec.Vec dealt.link.Body)
  (links : Slice (alloc.vec.Vec Std.U8)) (parts : Slice (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result Unit pingo.Abort) × mldsa.keccak.Stream ×
    dealt.fp.Ext × (alloc.vec.Vec dealt.link.Body))
  := do
  loop
    (fun (iter1, weights1, value1, bodies1) =>
      dealt.session.weigh_links_loop.body s pool kept links parts iter1
      weights1 value1 bodies1)
    (iter, weights, value, bodies)

/-- [glaze_helped::dealt::session::weigh_links]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.weigh_links
  (s : dealt.session.Pool) (pool : dealt.session.Rooted)
  (kept : dealt.session.Linked)
  (p : ((Slice (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec Std.U8))))
  (weights : mldsa.keccak.Stream) (value : dealt.fp.Ext)
  (bodies : alloc.vec.Vec dealt.link.Body) :
  Result ((core.result.Result Unit pingo.Abort) × mldsa.keccak.Stream ×
    dealt.fp.Ext × (alloc.vec.Vec dealt.link.Body))
  := do
  let (links, parts) := p
  let i := Slice.len links
  dealt.session.weigh_links_loop { start := 0#usize, «end» := i } s pool kept
    weights value bodies links parts

/-- [glaze_helped::dealt::session::read_link]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.read_link
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (pool : dealt.session.Rooted) (kept : dealt.session.Linked) (p : Std.Usize)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    pingo.Abort) × pingo.wire.Reader)
  := do
  let i ← key.dealt.Key.party key1
  if p = i
  then
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 kept.message
    ok (core.result.Result.Ok (v, alloc.vec.Vec.new Std.U8), r)
  else
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let d ← dealt.names.link_deal g pool.pid layout p
    let i1 ← dealt.names.linked_len layout
    let i2 ← key.dealt.Key.party key1
    dealt.session.read_dealt d i1 i2 r

/-- [glaze_helped::dealt::session::read_links]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.read_links_loop.body
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (layout : pingo.engine.Layout)
  (pool : dealt.session.Rooted) (kept : dealt.session.Linked)
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (links : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) pingo.Abort) × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (links, parts), r))
  | some p =>
    let (r1, r2) ←
      dealt.session.read_link
        { group := a, steering := t, groups := g, turn := t1 } layout pool kept
        p r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (link, part) := val
      let links1 ← alloc.vec.Vec.push links link
      let parts1 ← alloc.vec.Vec.push parts part
      ok (cont (iter1, r2, links1, parts1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
          (alloc.vec.Vec Std.U8))) (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2))

/-- [glaze_helped::dealt::session::read_links]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.read_links_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (t : glaze.steer.Table) (g : dealt.groups.Groups) (t1 : key.Turn)
  (layout : pingo.engine.Layout) (pool : dealt.session.Rooted)
  (kept : dealt.session.Linked) (r : pingo.wire.Reader)
  (links : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) pingo.Abort) × pingo.wire.Reader)
  := do
  loop
    (fun (iter1, r1, links1, parts1) => dealt.session.read_links_loop.body a t
      g t1 layout pool kept iter1 r1 links1 parts1)
    (iter, r, links, parts)

/-- [glaze_helped::dealt::session::read_links]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.read_links
  (key1 : key.dealt.Key) (layout : pingo.engine.Layout)
  (pool : dealt.session.Rooted) (kept : dealt.session.Linked)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) pingo.Abort) × pingo.wire.Reader)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  dealt.session.read_links_loop { start := 0#usize, «end» := g.d.row.t }
    key1.group key1.steering key1.groups key1.turn layout pool kept r
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ready]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.ready_loop0.body
  (pool : dealt.session.Rooted) (a : Array Std.U8 64#usize)
  (bodies : alloc.vec.Vec dealt.link.Body) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (values : zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big))) (dealt.session.Rooted ×
    (zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pool, values))
  | some p =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) pool.passed.points p
    let points ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «from» }
    let (_, b) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
        dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) values
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        dealt.link.Body) bodies p
    let (b2, weights1) ← dealt.link.small a p b1 points weights
    let b3 ← dealt.gf.Big.plus b b2
    let ((e, _), deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
        dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) values
    let values1 := deref_mut_back (e, b3)
    ok (cont (iter1, weights1, values1))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ready]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.ready_loop0
  (iter : core.ops.range.Range Std.Usize) (pool : dealt.session.Rooted)
  (a : Array Std.U8 64#usize) (weights : mldsa.keccak.Stream)
  (values : zeroize.Zeroizing (dealt.fp.Ext × dealt.gf.Big))
  (bodies : alloc.vec.Vec dealt.link.Body) («from» : Std.Usize) :
  Result (dealt.session.Rooted × (zeroize.Zeroizing (dealt.fp.Ext ×
    dealt.gf.Big)))
  := do
  loop
    (fun (iter1, weights1, values1) => dealt.session.Pool.ready_loop0.body pool
      a bodies «from» iter1 weights1 values1)
    (iter, weights, values)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ready]: loop body 1:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.ready_loop1.body
  (l : pingo.engine.Layout) («from» : Std.Usize) (spent : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp))) (pingo.engine.Layout ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, v, v1, v2))
  | some p =>
    let (v3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v p
    let i ← «from» + spent
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v3 { start := i }
    let s1 ←
      Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s
    let (v4, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec dealt.fp.Fp)) v2 p
    let i1 ← pingo.params.KAPPA + spent
    let (s2, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        dealt.fp.Fp) v4 { start := i1 }
    let s3 ←
      Slice.Insts.ZeroizeZeroize.zeroize
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes s2
    let (v5, index_mut_back4) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v1 p
    let i2 ← 64#usize * l.blocks
    let v6 ← alloc.vec.Vec.truncate Global v5 i2
    let v7 := index_mut_back4 v6
    let v8 := index_mut_back3 s3
    let v9 := index_mut_back2 v8
    let v10 := index_mut_back1 s1
    let v11 := index_mut_back v10
    ok (cont (iter1, v11, v7, v9))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ready]: loop 1:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.ready_loop1
  (iter : core.ops.range.Range Std.Usize) (l : pingo.engine.Layout)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec dealt.fp.Fp)) («from» : Std.Usize)
  (spent : Std.Usize) :
  Result (pingo.engine.Layout × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  loop
    (fun (iter1, v3, v4, v5) => dealt.session.Pool.ready_loop1.body l «from»
      spent iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ready]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.ready
  (self : dealt.session.Pool) (message : Slice Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage dealt.session.Stage.Ended
  match s with
  | dealt.session.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Coins _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Tossed _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Linked pool kept =>
    let r ← pingo.wire.Reader.new message
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let (r1, r2) ← dealt.session.read_links k self.layout pool kept r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (links, parts) := val
      let r3 ← pingo.wire.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref links
        let (linked, weights) ← dealt.names.linked kept.tr s2
        let values ←
          zeroize.Zeroizing.new (Pair.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes)
            (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) (dealt.fp.Ext.ZERO,
            dealt.gf.Big.ZERO)
        let i := alloc.vec.Vec.len links
        let bodies := alloc.vec.Vec.with_capacity dealt.link.Body i
        let s3 := alloc.vec.Vec.deref links
        let s4 := alloc.vec.Vec.deref parts
        let ((e, b), deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
            dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes)) values
        let (r4, weights1, e1, bodies1) ←
          dealt.session.weigh_links { self with stage := s1 } pool kept (s3,
            s4) weights e bodies
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let «from» ← dealt.session.first_twin self.layout
          let i1 := alloc.vec.Vec.len bodies1
          let values1 := deref_mut_back (e1, b)
          let (pool1, values2) ←
            dealt.session.Pool.ready_loop0 { start := 0#usize, «end» := i1 }
              pool kept.tr weights1 values1 bodies1 «from»
          let spent ← dealt.names.twins self.layout
          let i2 ← «from» + spent
          let (s5, index_mut_back) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
              pool1.passed.own { start := i2 }
          let s6 ←
            Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes
              s5
          let i3 := alloc.vec.Vec.len pool1.common
          let v := index_mut_back s6
          let (l, v1, v2, v3) ←
            dealt.session.Pool.ready_loop1 { start := 0#usize, «end» := i3 }
              self.layout pool1.passed.points pool1.common pool1.pooled «from»
              spent
          ok (core.result.Result.Ok (),
            {
              self
                with
                layout := l,
                stage :=
                  (dealt.session.Stage.Ready
                    {
                      pool1
                        with
                        passed := { pool1.passed with own := v, points := v1 },
                        common := v2,
                        pooled := v3
                    }
                    { tr := kept.tr, linked, values := values2 })
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame pingo.Abort) residual
          ok (r5, { self with stage := s1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r4, { self with stage := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r3, { self with stage := s1 })
  | dealt.session.Stage.Ready _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ahead]: loop body 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.session.Pool.ahead_loop.body
  (b : Std.Usize) (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (a1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec dealt.deal.Drafts))) (alloc.vec.Vec (alloc.vec.Vec
    dealt.deal.Drafts)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ←
      key.dealt.Key.party
        { group := a, steering := t, groups := g, turn := t1 }
    if p != i
    then
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
      let d ← dealt.names.block_deal g1 a1 b p
      let drafts ← dealt.deal.Deal.drafts d g
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec dealt.deal.Drafts)) v b
      let v2 ← alloc.vec.Vec.push v1 drafts
      let v3 := index_mut_back v2
      ok (cont (iter1, v3))
    else ok (cont (iter1, v))

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ahead]: loop 0:
    Source: 'glaze/helped/src/dealt/session.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.session.Pool.ahead_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table)
  (g : dealt.groups.Groups) (t1 : key.Turn) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts)) :
  Result (alloc.vec.Vec (alloc.vec.Vec dealt.deal.Drafts))
  := do
  loop
    (fun (iter1, v1) => dealt.session.Pool.ahead_loop.body b a t g t1 a1 iter1
      v1)
    (iter, v)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::ahead]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.ahead
  (self : dealt.session.Pool) (b : Std.Usize) :
  Result ((core.result.Result Unit pingo.Abort) × dealt.session.Pool)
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
  | dealt.session.Stage.Ready pool r =>
    let i := alloc.vec.Vec.len pool.blocks
    if b >= i
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          dealt.session.block.Block) pool.blocks b
      let b2 : Bool ←
        match b1 with
        | dealt.session.block.Block.Rooted _ => ok false
        | dealt.session.block.Block.Committed _ _ => ok false
        | dealt.session.block.Block.Bound _ _ _ => ok false
        | dealt.session.block.Block.Scored _ _ _ _ => ok false
        | dealt.session.block.Block.Proved _ => ok false
        | dealt.session.block.Block.Used => ok true
      if b2
      then ok (core.result.Result.Err pingo.Abort.Refused, self)
      else
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec dealt.deal.Drafts)) pool.ahead b
        let b3 ← alloc.vec.Vec.is_empty Global v
        if b3
        then
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let v1 ←
            dealt.session.Pool.ahead_loop
              { start := 0#usize, «end» := g.d.row.t } b key1.group
              key1.steering key1.groups key1.turn pool.pid pool.ahead
          ok (core.result.Result.Ok (),
            {
              self
                with
                stage :=
                  (dealt.session.Stage.Ready { pool with ahead := v1 } r)
            })
        else ok (core.result.Result.Err pingo.Abort.Refused, self)
  | dealt.session.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, self)

/-- [glaze_helped::dealt::session::{glaze_helped::dealt::session::Pool}::close]:
    Source: 'glaze/helped/src/dealt/session.rs' -/
def _root_.glaze_helped.dealt.session.Pool.close
  (self : dealt.session.Pool) (b : Std.Usize) : Result dealt.session.Pool := do
  match self.stage with
  | dealt.session.Stage.Named _ _ => ok self
  | dealt.session.Stage.Coins _ _ => ok self
  | dealt.session.Stage.Rooted _ _ => ok self
  | dealt.session.Stage.Tossed _ _ => ok self
  | dealt.session.Stage.Linked _ _ => ok self
  | dealt.session.Stage.Ready pool r =>
    let i := alloc.vec.Vec.len pool.blocks
    if b < i
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          dealt.session.block.Block) pool.blocks b
      let (v, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec dealt.deal.Drafts)) pool.ahead b
      let v1 ← alloc.vec.Vec.clear Global v
      let v2 := index_mut_back dealt.session.block.Block.Used
      let v3 := index_mut_back1 v1
      let pool1 ←
        dealt.session.forget { pool with blocks := v2, ahead := v3 }
          self.layout b
      ok { self with stage := (dealt.session.Stage.Ready pool1 r) }
    else ok self
  | dealt.session.Stage.Ended => ok self

end glaze_helped
