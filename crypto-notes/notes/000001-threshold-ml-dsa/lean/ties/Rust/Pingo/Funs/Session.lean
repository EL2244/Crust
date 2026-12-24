-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.AllocSrcVecMod
import Rust.Pingo.Funs.CoreSrcSliceCmp
import Rust.Pingo.Funs.Engine
import Rust.Pingo.Funs.Field
import Rust.Pingo.Funs.Hash
import Rust.Pingo.Funs.Key
import Rust.Pingo.Funs.Latent
import Rust.Pingo.Funs.Names
import Rust.Pingo.Funs.Nonce
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Relation
import Rust.Pingo.Funs.Score
import Rust.Pingo.Funs.Seeds
import Rust.Pingo.Funs.Steer
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.Tree
import Rust.Pingo.Funs.Wire
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SliceVecNe
import Rust.Std.Extra.SwapRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::session::KAPPA_MASK]
    Source: 'glaze/shared/src/session.rs' -/
@[global_simps, irreducible]
def _root_.pingo.session.KAPPA_MASK : Str := Rust.toStr "pingo/kappa"

/-- [pingo::session::EARLY]
    Source: 'glaze/shared/src/session.rs' -/
@[global_simps, irreducible] def _root_.pingo.session.EARLY : Str := Rust.toStr "pingo/early"

/-- [pingo::session::LATE]
    Source: 'glaze/shared/src/session.rs' -/
@[global_simps, irreducible] def _root_.pingo.session.LATE : Str := Rust.toStr "pingo/late"

/-- [pingo::session::TOSS]
    Source: 'glaze/shared/src/session.rs' -/
@[global_simps, irreducible] def _root_.pingo.session.TOSS : Str := Rust.toStr "pingo/toss"

/-- [pingo::session::{impl zeroize::Zeroize for pingo::session::Block}::zeroize]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Block.Insts.ZeroizeZeroize.zeroize
  (self : session.Block) : Result session.Block := do
  ok session.Block.Used

/-- Trait implementation: [pingo::session::{impl zeroize::Zeroize for pingo::session::Block}]
    Source: 'glaze/shared/src/session.rs' -/
@[reducible]
def _root_.pingo.session.Block.Insts.ZeroizeZeroize : zeroize.Zeroize session.Block := {
  zeroize := session.Block.Insts.ZeroizeZeroize.zeroize
}

/-- [pingo::session::{impl core::ops::drop::Drop for pingo::session::Rooted}::drop]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Rooted.Insts.CoreOpsDropDrop.drop
  (self : session.Rooted) : Result session.Rooted := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize)) self.ahead
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize)) self.kappa
  let v2 ← alloc.vec.Vec.clear Global self.blocks
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      session.Block.Insts.ZeroizeZeroize v2
  ok { self with kappa := v1, blocks := v3, ahead := v }

/-- Trait implementation: [pingo::session::{impl core::ops::drop::Drop for pingo::session::Rooted}]
    Source: 'glaze/shared/src/session.rs' -/
@[reducible]
def _root_.pingo.session.Rooted.Insts.CoreOpsDropDrop : core.ops.drop.Drop session.Rooted
  := {
  drop := session.Rooted.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::session::draws]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.draws
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (step : Std.U8) (fresh : Array Std.U8 32#usize) :
  Result glaze.draw.Draw
  := do
  let own ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs key1.place
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set key1.place
  let s ← lift (Array.to_slice own)
  let s1 ← lift (Array.to_slice pid)
  let a ← hash.number b
  let s2 ← lift (Array.to_slice a)
  let a1 ← hash.number party
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let s5 ← lift (Array.to_slice fresh)
  let s6 ← lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, s3, s4, s5 ]))
  glaze.draw.Draw.new (Rust.toStr "pingo/draw") s6

/-- [pingo::session::fix]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.fix_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : glaze.draw.Draw)
  (fixed : alloc.vec.Vec latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U8 32#usize)))) ((alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fixed, salts))
  | some _ =>
    let (f, r1) ← latent.fix r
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

/-- [pingo::session::fix]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.fix_loop
  (iter : core.ops.range.Range Std.Usize) (r : glaze.draw.Draw)
  (fixed : alloc.vec.Vec latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result ((alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, r1, fixed1, salts1) => session.fix_loop.body iter1 r1 fixed1
      salts1)
    (iter, r, fixed, salts)

/-- [pingo::session::fix]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.fix
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (seed : Array Std.U8 32#usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec latent.Fixed) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let r ← session.draws key1 pid b 4#u8 seed
  let fixed := alloc.vec.Vec.with_capacity latent.Fixed count
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) count
  let salts ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  session.fix_loop { start := 0#usize, «end» := count } r fixed salts

/-- [pingo::session::masked_leaf]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.masked_leaf_loop.body
  (f : latent.Fixed) (mask : seeds.Known)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (latent.Fixed × seeds.Known × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, mask, out))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Array.index_usize f.a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        mask.ints i
    let i4 ← i2 + i3
    let v1 ← alloc.vec.Vec.push v i4
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [pingo::session::masked_leaf]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.masked_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (f : latent.Fixed)
  (mask : seeds.Known) (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (latent.Fixed × seeds.Known × (zeroize.Zeroizing (alloc.vec.Vec
    Std.I128)))
  := do
  loop
    (fun (iter1, out1) => session.masked_leaf_loop.body f mask iter1 out1)
    (iter, out)

/-- [pingo::session::masked_leaf]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.masked_leaf
  (f : latent.Fixed) (mask : seeds.Known) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  let a ← params.SIZES
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  let v := alloc.vec.Vec.with_capacity Std.I128 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let (f1, mask1, out1) ←
    session.masked_leaf_loop { start := 0#usize, «end» := params.DIM } f mask
      out
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out1
  let i1 ← lift (UScalar.hcast .I128 f1.u)
  let i2 ← params.centre params.at.U
  let i3 ← i1 - i2
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
      mask1.ints params.at.U
  let i5 ← i3 + i4
  let v2 ← alloc.vec.Vec.push v1 i5
  ok (deref_mut_back v2)

/-- [pingo::session::masked_all]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.masked_all_loop.body
  (entries : Slice Std.I128) (late : seeds.Known)
  (iter : core.ops.range.Range Std.Usize)
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked
    let i1 ← Slice.index_usize entries i
    let i2 ← params.centre i
    let i3 ← i1 - i2
    let i4 ← i - params.LEAF
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        late.ints i4
    let i6 ← i3 + i5
    let v1 ← alloc.vec.Vec.push v i6
    let masked1 := deref_mut_back v1
    ok (cont (iter1, masked1))

/-- [pingo::session::masked_all]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.masked_all_loop
  (iter : core.ops.range.Range Std.Usize) (entries : Slice Std.I128)
  (late : seeds.Known) (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, masked1) => session.masked_all_loop.body entries late iter1
      masked1)
    (iter, masked)

/-- [pingo::session::masked_all]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.masked_all
  (f : latent.Fixed) (early : seeds.Known) (entries : Slice Std.I128)
  (late : seeds.Known) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  let masked ← session.masked_leaf f early
  let a ← params.SIZES
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  session.masked_all_loop { start := params.LEAF, «end» := i } entries late
    masked

/-- [pingo::session::parties]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.parties_loop.body
  (key1 : key.Key) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize places a
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        key1.set i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [pingo::session::parties]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.parties_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (places : Slice Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => session.parties_loop.body key1 places iter1 out1)
    (iter, out)

/-- [pingo::session::parties]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.parties
  (key1 : key.Key) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len places
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len places
  session.parties_loop { start := 0#usize, «end» := i1 } key1 places out

/-- [pingo::session::steer_all]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.steer_all_loop.body
  (key1 : key.Key) (mu : Array Std.U8 64#usize)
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
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let i ← 6#usize * k
    let i1 ← 6#usize * k
    let i2 ← i1 + 6#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U16 256#usize)) cells { start := i, «end» := i2 }
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let pick ← steer.steer g.steering mu s g1.d.row.active
    let b ← Slice.index_usize void k
    let pick1 ← if b
                then ok none
                else ok pick
    let out1 ← alloc.vec.Vec.push out pick1
    ok (cont (iter1, out1))

/-- [pingo::session::steer_all]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.steer_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (void : Slice Bool) (out : alloc.vec.Vec (Option glaze.steer.Pick)) :
  Result (alloc.vec.Vec (Option glaze.steer.Pick))
  := do
  loop
    (fun (iter1, out1) => session.steer_all_loop.body key1 mu cells void iter1
      out1)
    (iter, out)

/-- [pingo::session::steer_all]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.steer_all
  (key1 : key.Key) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (void : Slice Bool) :
  Result (alloc.vec.Vec (Option glaze.steer.Pick))
  := do
  let i := Slice.len void
  let out := alloc.vec.Vec.with_capacity (Option glaze.steer.Pick) i
  let i1 := Slice.len void
  session.steer_all_loop { start := 0#usize, «end» := i1 } key1 mu cells void
    out

/-- [pingo::session::kappa_known]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.kappa_known
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (turn : Std.Usize) :
  Result seeds.Known
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set key1.place
  let s ← lift (Array.to_slice (Array.make 2#usize [ turn, i ]))
  let v ← names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice names.KAPPA_SIZES)
  seeds.Seeds.known key1.seeds session.KAPPA_MASK s1 s2 0#usize

/-- [pingo::session::turn_of]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.turn_of
  (key1 : key.Key) (b : Std.Usize) :
  Result (core.result.Result key.Turn Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← params.Row.turns g.d.row
  let i1 ← b % i
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      key.Turn)) key1.turns i1
  match o with
  | none => ok (core.result.Result.Err Abort.Refused)
  | some turn => ok (core.result.Result.Ok turn)

/-- [pingo::session::own_kappa]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.own_kappa
  (key1 : key.Key) (turn : Std.Usize) :
  Result (core.result.Result (Array Std.I64 128#usize) Abort)
  := do
  let r ← session.turn_of key1 turn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← key.Turn.kappa_half val
    ok (core.result.Result.Ok a)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.I64 128#usize) (core.convert.FromSame Abort) residual

/-- [pingo::session::kappa_points]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.kappa_points
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (turn : Std.Usize)
  (p : Std.Usize) :
  Result seeds.Points
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set p
  let s ← lift (Array.to_slice (Array.make 2#usize [ turn, i ]))
  let v ← names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice names.KAPPA_SIZES)
  seeds.Seeds.points key1.seeds p session.KAPPA_MASK s1 s2 0#usize

/-- [pingo::session::early_known]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.early_known
  (key1 : key.Key) («name» : Slice Std.U8) : Result seeds.Known := do
  let a ← params.SIZES
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := params.LEAF }
  seeds.Seeds.known key1.seeds session.EARLY «name» s 0#usize

/-- [pingo::session::toss_point]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.toss_point
  (key1 : key.Key) (lst : Array Std.U8 64#usize) : Result field.Fe := do
  let s ← lift (Array.to_slice lst)
  seeds.Seeds.common key1.seeds session.TOSS s

/-- [pingo::session::gate]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.gate
  (key1 : key.Key) (other : Std.Usize) (ct1 : Array Std.U8 64#usize)
  (idle : Std.Usize) (keeper : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice (Array.make 2#usize [ idle, keeper ]))
  let input ← names.input ct1 s
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs other
  let i ← key.Key.pair key1 other
  let s1 := alloc.vec.Vec.deref input
  let s2 ← stream.one (Rust.toStr "pingo/gate") a i s1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (to_slice_mut_back s4)

/-- [pingo::session::{pingo::session::Pool}::name]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.name
  (key1 : alloc.sync.Arc key.Key) (request : Slice Std.U8)
  (most : engine.Layout) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (session.Pool × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← wire.Reader.new request
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
  let i := alloc.vec.Vec.len k.set
  let i1 ← 2#usize * i
  let (r1, r2) ← wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, r4) ← wire.Reader.number r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r5, r6) ← wire.Reader.number r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r7 ← wire.Reader.done r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let count ← val * val1
          let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
          let s := alloc.vec.Vec.deref k1.set
          let v ← names.request s { blocks := val, attempts := val1 }
          let b ←
            Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global
              core.cmp.PartialEqU8 request v
          if b
          then ok (core.result.Result.Err Abort.Refused)
          else
            if count = 0#usize
            then ok (core.result.Result.Err Abort.Refused)
            else
              let i2 ← params.MOST_ATTEMPTS
              if count > i2
              then ok (core.result.Result.Err Abort.Refused)
              else
                if val > most.blocks
                then ok (core.result.Result.Err Abort.Refused)
                else
                  if val1 > most.attempts
                  then ok (core.result.Result.Err Abort.Refused)
                  else
                    let s1 ← lift (Array.to_slice fresh)
                    let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
                    let a ← hash.bytes 32#usize (Rust.toStr "pingo/fresh") s2
                    let fresh1 ←
                      ct.open (Array.Insts.CoreMarkerCopy 32#usize
                        core.marker.CopyU8) a
                    let v1 ←
                      alloc.slice.Slice.to_vec core.clone.CloneU8 request
                    let s3 ← lift (Array.to_slice fresh1)
                    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                    ok (core.result.Result.Ok
                      ({
                         key := key1,
                         layout := { blocks := val, attempts := val1 },
                         stage := (session.Stage.Named v1 fresh1)
                       }, v2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [pingo::session::{pingo::session::Pool}::listed]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.listed
  (self : session.Pool) (list : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) × session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage session.Stage.Ended
  match s with
  | session.Stage.Named request fresh =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let «at» ← 32#usize * k.place
    let i := Slice.len list
    let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let i1 := alloc.vec.Vec.len k1.set
    let i2 ← 32#usize * i1
    if i != i2
    then ok (core.result.Result.Err Abort.Malformed, { self with stage := s1 })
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
      then ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
      else
        let k2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k2.group
        let s4 := alloc.vec.Vec.deref request
        let a ← names.pool g.kid s4 list
        ok (core.result.Result.Ok a, { self with stage := s1 })
  | session.Stage.Coins _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ready _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ended =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })

/-- [pingo::session::{pingo::session::Pool}::start]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.start
  (self : session.Pool) (list : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let (r, self1) ← session.Pool.listed self list
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.key
    let (engine1, out) ← engine.Engine.start k val self1.layout
    ok (core.result.Result.Ok out,
      { self1 with stage := (session.Stage.Coins val engine1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::session::{pingo::session::Pool}::roots_due]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.roots_due (self : session.Pool) : Result Bool := do
  match self.stage with
  | session.Stage.Named _ _ => ok false
  | session.Stage.Coins _ engine1 =>
    let b ← engine.Engine.at_verdict engine1
    if b
    then ok true
    else ok false
  | session.Stage.Rooted _ _ => ok false
  | session.Stage.Tossed _ _ _ _ => ok false
  | session.Stage.Ready _ _ => ok false
  | session.Stage.Ended => ok false

/-- [pingo::session::{pingo::session::Pool}::coins]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.coins
  (self : session.Pool) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage session.Stage.Ended
  match s with
  | session.Stage.Named _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Coins pid engine1 =>
    let b ← engine.Engine.at_verdict engine1
    if b
    then ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
    else
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let r ← engine.Engine.step engine1 k reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | engine.Next.Send engine2 out =>
          ok (core.result.Result.Ok out,
            { self with stage := (session.Stage.Coins pid engine2) })
        | engine.Next.Pass _ =>
          ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1, { self with stage := s1 })
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ready _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ended =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })

/-- [pingo::session::{pingo::session::Pool}::root]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.root_loop.body
  («name» : alloc.vec.Vec Std.U8) (mask : seeds.Known)
  (fixed : alloc.vec.Vec latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some k =>
    let s := alloc.vec.Vec.deref «name»
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        salts
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice latent.Fixed)
        fixed k
    let z ← session.masked_leaf f mask
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let a1 ← names.leaf s k a s1
    let leaves1 ← alloc.vec.Vec.push leaves a1
    ok (cont (iter1, leaves1))

/-- [pingo::session::{pingo::session::Pool}::root]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.root_loop
  (iter : core.ops.range.Range Std.Usize) («name» : alloc.vec.Vec Std.U8)
  (mask : seeds.Known) (fixed : alloc.vec.Vec latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, leaves1) => session.Pool.root_loop.body «name» mask fixed
      salts iter1 leaves1)
    (iter, leaves)

/-- [pingo::session::{pingo::session::Pool}::root]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.root
  (self : session.Pool) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (fresh : Array Std.U8 32#usize) (out : alloc.vec.Vec Std.U8) :
  Result (session.Block × (alloc.vec.Vec Std.U8))
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let party ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      key1.set key1.place
  let i ← params.Row.turns g.d.row
  let i1 ← b % i
  let o ← names.slot g.d.row i1 key1.place
  let b1 := core.option.Option.is_none o
  if b1
  then ok (session.Block.Idle, out)
  else
    let s ← lift (Array.to_slice (Array.make 2#usize [ b, party ]))
    let «name» ← names.input pid s
    let s1 := alloc.vec.Vec.deref «name»
    let mask ← session.early_known key1 s1
    let d ← session.draws key1 pid b 3#u8 fresh
    let (a, _) ← glaze.draw.Draw.key d
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let (fixed, salts) ← session.fix key1 pid b a1 self.layout.attempts
    let leaves :=
      alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) self.layout.attempts
    let leaves1 ←
      session.Pool.root_loop
        { start := 0#usize, «end» := self.layout.attempts } «name» mask fixed
        salts leaves
    let s2 := alloc.vec.Vec.deref leaves1
    ct.open_slice (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) s2
    let s3 := alloc.vec.Vec.deref «name»
    let s4 := alloc.vec.Vec.deref leaves1
    let nodes ← tree.build s3 s4
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) nodes 1#usize
    let s5 ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
    ok (session.Block.Rooted { seed := z, mask, nodes }, out1)

/-- [pingo::session::{pingo::session::Pool}::mask_kappa]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.mask_kappa_loop0.body
  (mask : seeds.Known) (own : zeroize.Zeroizing (Array Std.I64 128#usize))
  (iter : core.ops.range.Range Std.Usize)
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (seeds.Known × (zeroize.Zeroizing (alloc.vec.Vec
    Std.I128))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (mask, masked))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) own
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        mask.ints i
    let i4 ← i2 + i3
    let v1 ← alloc.vec.Vec.push v i4
    let masked1 := deref_mut_back v1
    ok (cont (iter1, masked1))

/-- [pingo::session::{pingo::session::Pool}::mask_kappa]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.mask_kappa_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : seeds.Known)
  (own : zeroize.Zeroizing (Array Std.I64 128#usize))
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (seeds.Known × (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  loop
    (fun (iter1, masked1) => session.Pool.mask_kappa_loop0.body mask own iter1
      masked1)
    (iter, masked)

/-- [pingo::session::{pingo::session::Pool}::mask_kappa]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.mask_kappa_loop1.body
  (mask : seeds.Known) (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v i
    let f ← field.Fe.signed i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        mask.points.ints i
    let f2 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let points1 ← alloc.vec.Vec.push points f2
    ok (cont (iter1, points1))

/-- [pingo::session::{pingo::session::Pool}::mask_kappa]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.mask_kappa_loop1
  (iter : core.ops.range.Range Std.Usize) (mask : seeds.Known)
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (points : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, points1) => session.Pool.mask_kappa_loop1.body mask masked
      iter1 points1)
    (iter, points)

/-- [pingo::session::{pingo::session::Pool}::mask_kappa]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.mask_kappa
  (self : session.Pool) (pid : Array Std.U8 64#usize) (turn : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec field.Fe) Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let mask ← session.kappa_known key1 pid turn
  let r ← session.own_kappa key1 turn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let own ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) val
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) own
    let s ← lift (Array.to_slice a)
    let i := Slice.len s
    let v := alloc.vec.Vec.with_capacity Std.I128 i
    let masked ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) own
    let s1 ← lift (Array.to_slice a1)
    let i1 := Slice.len s1
    let (mask1, masked1) ←
      session.Pool.mask_kappa_loop0 { start := 0#usize, «end» := i1 } mask own
        masked
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s2 := alloc.vec.Vec.deref v1
    let s3 ← lift (Array.to_slice names.KAPPA_SIZES)
    let b ← wire.masked_fit s2 s3 g.d.extra
    let b1 ← ct.open core.core.marker.CopyBool b
    if b1
    then
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I128.Insts.ZeroizeDefaultIsZeroes)) masked1
      let s4 := alloc.vec.Vec.deref v2
      ct.open_slice core.marker.CopyI128 s4
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I128.Insts.ZeroizeDefaultIsZeroes)) masked1
      let s5 := alloc.vec.Vec.deref v3
      let s6 ← lift (Array.to_slice names.KAPPA_SIZES)
      let out1 ← wire.pack_masked s5 s6 g.d.extra out
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) own
      let s7 ← lift (Array.to_slice a2)
      let i2 := Slice.len s7
      let points := alloc.vec.Vec.with_capacity field.Fe i2
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) own
      let s8 ← lift (Array.to_slice a3)
      let i3 := Slice.len s8
      let points1 ←
        session.Pool.mask_kappa_loop1 { start := 0#usize, «end» := i3 } mask1
          masked1 points
      ok (core.result.Result.Ok points1, out1)
    else ok (core.result.Result.Err Abort.Own, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec field.Fe) (core.convert.FromSame Abort) residual
    ok (r1, out)

/-- [pingo::session::{pingo::session::Pool}::mask_all]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.mask_all_loop.body
  (self : session.Pool) (pid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (kappa : Slice (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))) × (alloc.vec.Vec Std.U8)) ((core.result.Result
    Unit Abort) × (Slice (alloc.vec.Vec (alloc.vec.Vec field.Fe))) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), kappa, out))
  | some turn =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k.group
    let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let o1 ← names.slot g.d.row turn k1.place
    match o1 with
    | none => ok (cont (iter1, kappa, out))
    | some slot =>
      let (r, out1) ← session.Pool.mask_kappa self pid turn out
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (v, index_mut_back) ← Slice.index_mut_usize kappa turn
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec field.Fe)) v slot
        let v1 := index_mut_back1 val
        let s := index_mut_back v1
        ok (cont (iter1, s, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (done (r1, kappa, out1))

/-- [pingo::session::{pingo::session::Pool}::mask_all]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.mask_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : session.Pool)
  (pid : Array Std.U8 64#usize)
  (kappa : Slice (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, kappa1, out1) => session.Pool.mask_all_loop.body self pid
      iter1 kappa1 out1)
    (iter, kappa, out)

/-- [pingo::session::{pingo::session::Pool}::mask_all]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.mask_all
  (self : session.Pool) (pid : Array Std.U8 64#usize)
  (kappa : Slice (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len kappa
  session.Pool.mask_all_loop { start := 0#usize, «end» := i } self pid kappa
    out

/-- [pingo::session::{pingo::session::Pool}::plant]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.plant_loop.body
  (a : alloc.sync.Arc key.Key) (i : Std.Usize) (i1 : Std.Usize)
  (s : session.Stage) (pid : Array Std.U8 64#usize)
  (fresh : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (blocks : alloc.vec.Vec session.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec session.Block)) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec session.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, blocks))
  | some b =>
    let (b1, out1) ←
      session.Pool.root
        { key := a, layout := { blocks := i, attempts := i1 }, stage := s } pid
        b fresh out
    let blocks1 ← alloc.vec.Vec.push blocks b1
    ok (cont (iter1, out1, blocks1))

/-- [pingo::session::{pingo::session::Pool}::plant]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.plant_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Key)
  (i : Std.Usize) (i1 : Std.Usize) (s : session.Stage)
  (pid : Array Std.U8 64#usize) (fresh : Array Std.U8 32#usize)
  (out : alloc.vec.Vec Std.U8) (blocks : alloc.vec.Vec session.Block) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec session.Block))
  := do
  loop
    (fun (iter1, out1, blocks1) => session.Pool.plant_loop.body a i i1 s pid
      fresh iter1 out1 blocks1)
    (iter, out, blocks)

/-- [pingo::session::{pingo::session::Pool}::plant]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.plant
  (self : session.Pool) (pid : Array Std.U8 64#usize) (coins : engine.Coins)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← names.roots_len g.d self.layout key1.place
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fe.Insts.CoreCloneClone) (alloc.vec.Vec.new field.Fe)
      g.d.row.active
  let i1 ← names.turns g.d.row self.layout
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec field.Fe.Insts.CoreCloneClone)) v i1
  let kappa ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize))) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)))
      kappa
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (r, s1, out1) ← session.Pool.mask_all self pid s out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let blocks := alloc.vec.Vec.with_capacity session.Block self.layout.blocks
    let v3 := deref_mut_back1 s1
    let kappa1 := deref_mut_back v3
    let (out2, blocks1) ←
      session.Pool.plant_loop { start := 0#usize, «end» := self.layout.blocks }
        self.key self.layout.blocks self.layout.attempts self.stage pid fresh
        out1 blocks
    let (v4, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)))
        kappa1
    let (kappa2, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
        (alloc.vec.Vec field.Fe))) v4
    let ahead ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec
        (core.clone.CloneallocvecVec field.Fe.Insts.CoreCloneClone))
        (alloc.vec.Vec.new (alloc.vec.Vec field.Fe)) self.layout.blocks
    let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU8 out2
    ok (core.result.Result.Ok out2,
      {
        self
          with
          stage :=
            (session.Stage.Rooted
              { pid, coins, kappa := kappa2, blocks := blocks1, ahead }
              v5)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [pingo::session::{pingo::session::Pool}::roots]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.roots
  (self : session.Pool) (reply : Slice Std.U8) (fresh : Array Std.U8 32#usize)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage session.Stage.Ended
  match s with
  | session.Stage.Named _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Coins pid engine1 =>
    let b ← engine.Engine.at_verdict engine1
    if b
    then
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let r ← engine.Engine.step engine1 k reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | engine.Next.Send _ _ =>
          ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
        | engine.Next.Pass coins =>
          session.Pool.plant { self with stage := s1 } pid coins fresh
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1, { self with stage := s1 })
    else ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ready _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ended =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })

/-- [pingo::session::unmask_kappa]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.unmask_kappa_loop.body
  (masked : Slice Std.I128) (v : alloc.vec.Vec field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize masked i
    let f ← field.Fe.signed i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let f2 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [pingo::session::unmask_kappa]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.unmask_kappa_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.I128)
  (v : alloc.vec.Vec field.Fe) (out : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, out1) => session.unmask_kappa_loop.body masked v iter1 out1)
    (iter, out)

/-- [pingo::session::unmask_kappa]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.unmask_kappa
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (turn : Std.Usize)
  (p : Std.Usize) (masked : Slice Std.I128) :
  Result (alloc.vec.Vec field.Fe)
  := do
  let mask ← session.kappa_points key1 pid turn p
  let i := alloc.vec.Vec.len mask.ints
  let out := alloc.vec.Vec.with_capacity field.Fe i
  let i1 := alloc.vec.Vec.len mask.ints
  session.unmask_kappa_loop { start := 0#usize, «end» := i1 } masked 
    mask.ints out

/-- [pingo::session::read_other]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.read_other
  (mine : Bool) (own : Slice Std.U8) (r : wire.Reader) (len : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × wire.Reader)
  := do
  if mine
  then
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 own
    ok (core.result.Result.Ok v, r)
  else
    let (r1, r2) ← wire.Reader.take r len
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      ok (core.result.Result.Ok v, r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, r2)

/-- [pingo::session::read_all]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.read_all_loop.body
  (i : Std.Usize) (layout : engine.Layout) (own : Slice Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.I64) (i9 : Std.Usize)
  (i10 : Std.I64) (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.U16)
  (i14 : Std.I128) (i15 : Std.I128) (i16 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (roots : alloc.vec.Vec names.Roots) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec names.Roots))
    ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec names.Roots)) Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (messages, roots), r))
  | some p =>
    let i17 ←
      names.roots_len
        {
          row :=
            {
              t := i1,
              n := i2,
              f := i3,
              active := i4,
              dev1 := i5,
              dev2 := i6,
              b := i7,
              level := i8,
              chain := i9
            },
          b := i10,
          low := i11,
          high := i12,
          far := i13,
          half := i14,
          tolerance := i15,
          extra := i16
        } layout p
    let (r1, r2) ← session.read_other (p = i) own r i17
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let messages1 ← alloc.vec.Vec.push messages val
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) messages1 p
      let s := alloc.vec.Vec.deref v
      let r3 ←
        names.read_roots
          {
            row :=
              {
                t := i1,
                n := i2,
                f := i3,
                active := i4,
                dev1 := i5,
                dev2 := i6,
                b := i7,
                level := i8,
                chain := i9
              },
            b := i10,
            low := i11,
            high := i12,
            far := i13,
            half := i14,
            tolerance := i15,
            extra := i16
          } layout p s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let roots1 ← alloc.vec.Vec.push roots val1
        ok (cont (iter1, r2, messages1, roots1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
            names.Roots)) (core.convert.FromSame Abort) residual
        ok (done (r4, r2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
          names.Roots)) (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [pingo::session::read_all]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.read_all_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (layout : engine.Layout) (own : Slice Std.U8) (r : wire.Reader)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.I64) (i9 : Std.Usize)
  (i10 : Std.I64) (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.U16)
  (i14 : Std.I128) (i15 : Std.I128) (i16 : Std.U32)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (roots : alloc.vec.Vec names.Roots) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec names.Roots)) Abort) × wire.Reader)
  := do
  loop
    (fun (iter1, r1, messages1, roots1) => session.read_all_loop.body i layout
      own i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 iter1 r1
      messages1 roots1)
    (iter, r, messages, roots)

/-- [pingo::session::read_all]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.read_all
  (key1 : key.Key) (layout : engine.Layout) (own : Slice Std.U8)
  (r : wire.Reader) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec names.Roots)) Abort) × wire.Reader)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let messages := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) g.d.row.t
  let roots := alloc.vec.Vec.with_capacity names.Roots g.d.row.t
  session.read_all_loop { start := 0#usize, «end» := g.d.row.t } key1.place
    layout own r g.d.row.t g.d.row.n g.d.row.f g.d.row.active g.d.row.dev1
    g.d.row.dev2 g.d.row.b g.d.row.level g.d.row.chain g.d.b g.d.low 
    g.d.high g.d.far g.d.half g.d.tolerance g.d.extra messages roots

/-- [pingo::session::{pingo::session::Pool}::toss]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.toss_loop0_loop0.body
  (a : Array Std.U8 64#usize) (a1 : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (roots : alloc.vec.Vec names.Roots)
  (turn : Std.Usize) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec field.Fe)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some a2 =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a2
    if p != i
    then
      let r ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice names.Roots)
          roots p
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.I128)) r.kappa turn
      let s1 := alloc.vec.Vec.deref v4
      let v5 ←
        session.unmask_kappa
          {
            group := a1,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } a turn p s1
      let (v6, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec field.Fe))) v3 turn
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec field.Fe)) v6 a2
      let v7 := index_mut_back1 v5
      let v8 := index_mut_back v7
      ok (cont (iter1, v8))
    else ok (cont (iter1, v3))

/-- [pingo::session::{pingo::session::Pool}::toss]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.toss_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (a1 : alloc.sync.Arc key.Group) (v1 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (s : seeds.Seeds)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Option key.Turn)) (roots : alloc.vec.Vec names.Roots)
  (turn : Std.Usize) (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  := do
  loop
    (fun (iter1, v4) => session.Pool.toss_loop0_loop0.body a a1 v1 i s v2 v3
      roots turn actives iter1 v4)
    (iter, v)

/-- [pingo::session::{pingo::session::Pool}::toss]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.toss_loop0.body
  (a : Array Std.U8 64#usize) (a1 : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (d : params.Derived)
  (roots : alloc.vec.Vec names.Roots) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec field.Fe)))) ((alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))) × params.Derived))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v3, d))
  | some turn =>
    let actives ← params.Row.actives d.row turn
    let i1 := alloc.vec.Vec.len actives
    let v4 ←
      session.Pool.toss_loop0_loop0 { start := 0#usize, «end» := i1 } a v3 a1 v
        i s v1 v2 roots turn actives
    ok (cont (iter1, v4))

/-- [pingo::session::{pingo::session::Pool}::toss]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.toss_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (a1 : alloc.sync.Arc key.Group) (v1 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (s : seeds.Seeds)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Option key.Turn)) (d : params.Derived)
  (roots : alloc.vec.Vec names.Roots) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) ×
    params.Derived)
  := do
  loop
    (fun (iter1, v4) => session.Pool.toss_loop0.body a a1 v1 i s v2 v3 d roots
      iter1 v4)
    (iter, v)

/-- [pingo::session::{pingo::session::Pool}::toss]: loop body 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.toss_loop1.body
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec names.Roots)
  (kept : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    names.Roots) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))))
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some p =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        names.Roots) roots p
    let (v, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8
        64#usize)) r.roots
    let kept1 ← alloc.vec.Vec.push kept v
    let roots1 := index_mut_back { r with roots := v1 }
    ok (cont (iter1, roots1, kept1))

/-- [pingo::session::{pingo::session::Pool}::toss]: loop 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.toss_loop1
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec names.Roots)
  (kept : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, roots1, kept1) => session.Pool.toss_loop1.body iter1 roots1
      kept1)
    (iter, roots, kept)

/-- [pingo::session::{pingo::session::Pool}::toss]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.toss
  (self : session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage session.Stage.Ended
  match s with
  | session.Stage.Named _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Coins _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Rooted pool own =>
    let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let r ← wire.Reader.new request
    let s2 := alloc.vec.Vec.deref own
    let (r1, r2) ← session.read_all key1 self.layout s2 r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (messages, roots) := val
      let r3 ← wire.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 := alloc.vec.Vec.deref messages
        let lst ← names.list pool.pid s3
        let i := alloc.vec.Vec.len pool.kappa
        let (v, d) ←
          session.Pool.toss_loop0 { start := 0#usize, «end» := i } pool.pid
            pool.kappa key1.group key1.set key1.place key1.seeds key1.pairs
            key1.turns g.d roots
        let f ← session.toss_point key1 lst
        let point ← ct.open field.Fe.Insts.CoreMarkerCopy f
        let kept :=
          alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U8 64#usize))
            d.row.t
        let kept1 ←
          session.Pool.toss_loop1 { start := 0#usize, «end» := d.row.t } roots
            kept
        let a ← field.Fe.encode point
        let s4 ← lift (Array.to_slice a)
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        ok (core.result.Result.Ok v1,
          {
            self
              with
              stage :=
                (session.Stage.Tossed { pool with kappa := v } lst point kept1)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r4, { self with stage := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := s1 })
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ready _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ended =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })

/-- [pingo::session::read_value]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.read_value_loop.body
  (x : field.Fe) (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (power : field.Fe) (value : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    field.Fe × field.Fe) ((core.result.Result field.Fe Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok value, r))
  | some _ =>
    let (r1, r2) ← wire.Reader.field r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← field.Fe.Insts.CoreOpsArithMulFeFe.mul val power
      let value1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add value f
      let power1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul power x
      ok (cont (iter1, r2, power1, value1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          field.Fe (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [pingo::session::read_value]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.read_value_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader) (x : field.Fe)
  (power : field.Fe) (value : field.Fe) :
  Result ((core.result.Result field.Fe Abort) × wire.Reader)
  := do
  loop
    (fun (iter1, r1, power1, value1) => session.read_value_loop.body x iter1 r1
      power1 value1)
    (iter, r, power, value)

/-- [pingo::session::read_value]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.read_value
  (key1 : key.Key) (r : wire.Reader) :
  Result ((core.result.Result field.Fe Abort) × wire.Reader)
  := do
  let i ← lift (UScalar.cast .U64 key1.place)
  let i1 ← i + 1#u64
  let x ← field.Fe.small i1
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i2 ← g.d.row.f + 1#usize
  session.read_value_loop { start := 0#usize, «end» := i2 } r x field.Fe.ONE
    field.Fe.ZERO

/-- [pingo::session::{pingo::session::Pool}::ready]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.ready
  (self : session.Pool) (coefficients : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × session.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage session.Stage.Ended
  match s with
  | session.Stage.Named _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Coins _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Rooted _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Tossed pool lst point roots =>
    let r ← wire.Reader.new coefficients
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let (r1, r2) ← session.read_value k r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r3 ← wire.Reader.done r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ←
          core.cmp.PartialEq.ne.trait_default field.Fe.Insts.CoreCmpPartialEqFe
            val point
        if b
        then ok (core.result.Result.Err Abort.Test, { self with stage := s1 })
        else
          let tr ← names.turn lst pool.coins coefficients
          ok (core.result.Result.Ok (),
            { self with stage := (session.Stage.Ready pool { tr, roots }) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r4, { self with stage := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := s1 })
  | session.Stage.Ready _ _ =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })
  | session.Stage.Ended =>
    ok (core.result.Result.Err Abort.Refused, { self with stage := s1 })

/-- [pingo::session::early_points]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.early_points
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (b : Std.Usize)
  (p : Std.Usize) :
  Result (alloc.vec.Vec field.Fe)
  := do
  if p != key1.place
  then
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        key1.set p
    let s ← lift (Array.to_slice (Array.make 2#usize [ b, i ]))
    let «name» ← names.input pid s
    let s1 := alloc.vec.Vec.deref «name»
    let a ← params.SIZES
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := params.LEAF }
    let mask ← seeds.Seeds.points key1.seeds p session.EARLY s1 s2 0#usize
    let (points, _) := core.mem.swap (alloc.vec.Vec.new field.Fe) mask.ints
    ok points
  else ok (alloc.vec.Vec.new field.Fe)

/-- [pingo::session::{pingo::session::Pool}::ahead]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.ahead_loop.body
  (b : Std.Usize) (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (a1 : Array Std.U8 64#usize)
  (actives : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec field.Fe)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some a2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a2
    let points ←
      session.early_points
        {
          group := a,
          set := v,
          place := i,
          seeds := s,
          pairs := v1,
          turns := v2
        } a1 b i1
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec field.Fe))) v3 b
    let v5 ← alloc.vec.Vec.push v4 points
    let v6 := index_mut_back v5
    ok (cont (iter1, v6))

/-- [pingo::session::{pingo::session::Pool}::ahead]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.ahead_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (a1 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  := do
  loop
    (fun (iter1, v4) => session.Pool.ahead_loop.body b a v i s v1 v2 a1 actives
      iter1 v4)
    (iter, v3)

/-- [pingo::session::{pingo::session::Pool}::ahead]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.ahead
  (self : session.Pool) (b : Std.Usize) :
  Result ((core.result.Result Unit Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool r =>
    let i := alloc.vec.Vec.len pool.blocks
    if b >= i
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          session.Block) pool.blocks b
      let b2 : Bool ←
        match b1 with
        | session.Block.Idle => ok false
        | session.Block.Approved _ => ok false
        | session.Block.Rooted _ => ok false
        | session.Block.Committed _ _ => ok false
        | session.Block.Bound _ _ _ => ok false
        | session.Block.Scored _ _ _ _ => ok false
        | session.Block.Proved _ => ok false
        | session.Block.Used => ok true
      if b2
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool.ahead b
        let b3 ← alloc.vec.Vec.is_empty Global v
        if b3
        then
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let g1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let i1 ← params.Row.turns g1.d.row
          let i2 ← b % i1
          let actives ← params.Row.actives g.d.row i2
          let i3 := alloc.vec.Vec.len actives
          let v1 ←
            session.Pool.ahead_loop { start := 0#usize, «end» := i3 } b
              key1.group key1.set key1.place key1.seeds key1.pairs key1.turns
              pool.pid pool.ahead actives
          ok (core.result.Result.Ok (),
            {
              self
                with
                stage := (session.Stage.Ready { pool with ahead := v1 } r)
            })
        else ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::{pingo::session::Pool}::close]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.close
  (self : session.Pool) (b : Std.Usize) : Result session.Pool := do
  match self.stage with
  | session.Stage.Named _ _ => ok self
  | session.Stage.Coins _ _ => ok self
  | session.Stage.Rooted _ _ => ok self
  | session.Stage.Tossed _ _ _ _ => ok self
  | session.Stage.Ready pool r =>
    let i := alloc.vec.Vec.len pool.blocks
    if b < i
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          session.Block) pool.blocks b
      let (v, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool.ahead b
      let v1 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) v
      let v2 := index_mut_back session.Block.Used
      let v3 := index_mut_back1 v1
      ok
        {
          self
            with
            stage :=
              (session.Stage.Ready { pool with blocks := v2, ahead := v3 } r)
        }
    else ok self
  | session.Stage.Ended => ok self

/-- [pingo::session::take]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.take_loop.body
  (v : alloc.vec.Vec session.Block) (r : wire.Reader)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec field.Fe)))) ((alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec field.Fe))) × (Slice Std.U8) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, r.b, r.at))
  | some old =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice session.Block)
        v old
    match b with
    | session.Block.Idle => ok (cont (iter1, v1))
    | session.Block.Approved _ => ok (cont (iter1, v1))
    | session.Block.Rooted _ => ok (cont (iter1, v1))
    | session.Block.Committed _ _ => ok (cont (iter1, v1))
    | session.Block.Bound _ _ _ => ok (cont (iter1, v1))
    | session.Block.Scored _ _ _ _ => ok (cont (iter1, v1))
    | session.Block.Proved _ => ok (cont (iter1, v1))
    | session.Block.Used =>
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec field.Fe))) v1 old
      let v3 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) v2
      let v4 := index_mut_back v3
      ok (cont (iter1, v4))

/-- [pingo::session::take]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec session.Block)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe)))
  (r : wire.Reader) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) × (Slice
    Std.U8) × Std.Usize)
  := do
  loop
    (fun (iter1, v2) => session.take_loop.body v r iter1 v2)
    (iter, v1)

/-- [pingo::session::take]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.take
  (pool : session.Rooted) (r : wire.Reader) :
  Result ((core.result.Result (Std.Usize × session.Block) Abort) ×
    session.Rooted × wire.Reader)
  := do
  let (r1, r2) ← wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len pool.blocks
    if val >= i
    then ok (core.result.Result.Err Abort.Refused, pool, r2)
    else
      let i1 := alloc.vec.Vec.len pool.blocks
      let (v, s, i2) ←
        session.take_loop { start := 0#usize, «end» := i1 } pool.blocks
          pool.ahead r2
      let (b, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          session.Block) pool.blocks val
      let (block, b1) := core.mem.replace b session.Block.Used
      let v1 := index_mut_back b1
      ok (core.result.Result.Ok (val, block),
        { pool with blocks := v1, ahead := v }, { b := s, «at» := i2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × session.Block) (core.convert.FromSame Abort) residual
    ok (r3, pool, r2)

/-- [pingo::session::attempt]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.attempt
  (r : wire.Reader) (layout : engine.Layout) :
  Result ((core.result.Result Std.Usize Abort) × wire.Reader)
  := do
  let (r1, r2) ← wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val < layout.attempts
    then ok (core.result.Result.Ok val, r2)
    else ok (core.result.Result.Err Abort.Refused, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [pingo::session::scores]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.scores_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec Std.U16)) ((core.result.Result (alloc.vec.Vec Std.U16)
    Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← wire.Reader.score r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U16) (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [pingo::session::scores]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.scores_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec Std.U16) :
  Result ((core.result.Result (alloc.vec.Vec Std.U16) Abort) × wire.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => session.scores_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [pingo::session::scores]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.scores
  (r : wire.Reader) (active : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U16) Abort) × wire.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U16 active
  session.scores_loop { start := 0#usize, «end» := active } r out

/-- [pingo::session::arrays]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.arrays_loop.body
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec (Array Std.U8 N)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (Array Std.U8 N))) ((core.result.Result (alloc.vec.Vec
    (Array Std.U8 N)) Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, r))
  | some _ =>
    let (r1, r2) ← wire.Reader.array N r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array Std.U8 N)) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [pingo::session::arrays]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.arrays_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (out : alloc.vec.Vec (Array Std.U8 N)) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 N)) Abort) ×
    wire.Reader)
  := do
  loop
    (fun (iter1, r1, out1) => session.arrays_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [pingo::session::arrays]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.arrays
  (N : Std.Usize) (r : wire.Reader) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 N)) Abort) ×
    wire.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 N) count
  session.arrays_loop { start := 0#usize, «end» := count } r out

/-- [pingo::session::read_folding]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.read_folding_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (folding : Array field.Fe 19#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader × (Array
    field.Fe 19#usize)) ((core.result.Result (Array field.Fe 19#usize) Abort) ×
    wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok folding, r))
  | some i =>
    let (r1, r2) ← wire.Reader.field r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.update folding i val
      ok (cont (iter1, r2, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array field.Fe 19#usize) (core.convert.FromSame Abort) residual
      ok (done (r3, r2))

/-- [pingo::session::read_folding]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.read_folding_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (folding : Array field.Fe 19#usize) :
  Result ((core.result.Result (Array field.Fe 19#usize) Abort) × wire.Reader)
  := do
  loop
    (fun (iter1, r1, folding1) => session.read_folding_loop.body iter1 r1
      folding1)
    (iter, r, folding)

/-- [pingo::session::read_folding]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.read_folding
  (r : wire.Reader) :
  Result ((core.result.Result (Array field.Fe 19#usize) Abort) × wire.Reader)
  := do
  let folding := Array.repeat 19#usize field.Fe.ZERO
  session.read_folding_loop { start := 0#usize, «end» := params.FOLD } r
    folding

/-- [pingo::session::write_proof]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.write_proof_loop0.body
  (path : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (proof : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done proof)
  | some i =>
    let a ← Slice.index_usize path i
    let s ← lift (Array.to_slice a)
    let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s
    ok (cont (iter1, proof1))

/-- [pingo::session::write_proof]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.write_proof_loop0
  (iter : core.ops.range.Range Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) (proof : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, proof1) => session.write_proof_loop0.body path iter1 proof1)
    (iter, proof)

/-- [pingo::session::write_proof]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.write_proof_loop1.body
  (folding : Array field.Fe 19#usize) (iter : core.ops.range.Range Std.Usize)
  (proof : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done proof)
  | some i =>
    let f ← Array.index_usize folding i
    let a ← field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s
    ok (cont (iter1, proof1))

/-- [pingo::session::write_proof]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.write_proof_loop1
  (iter : core.ops.range.Range Std.Usize) (folding : Array field.Fe 19#usize)
  (proof : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, proof1) => session.write_proof_loop1.body folding iter1
      proof1)
    (iter, proof)

/-- [pingo::session::write_proof]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.write_proof
  (key1 : key.Key) (layout : engine.Layout) (salt : Array Std.U8 32#usize)
  (path : Slice (Array Std.U8 64#usize)) (masked : Slice Std.I128)
  (folding : Array field.Fe 19#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← names.proof_len g.d layout
  let proof := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice salt)
  let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s
  let i1 := Slice.len path
  let proof2 ←
    session.write_proof_loop0 { start := 0#usize, «end» := i1 } path proof1
  let a ← params.SIZES
  let s1 ← lift (Array.to_slice a)
  let proof3 ← wire.pack_masked masked s1 g.d.extra proof2
  session.write_proof_loop1 { start := 0#usize, «end» := params.FOLD } folding
    proof3

/-- [pingo::session::read_proof]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.read_proof
  (key1 : key.Key) (layout : engine.Layout) (bytes : Slice Std.U8) :
  Result (core.result.Result session.Proof Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← tree.depth layout.attempts
    let (r3, r4) ← session.arrays 64#usize r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← params.SIZES
      let s ← lift (Array.to_slice a)
      let i1 ← wire.masked_len s g.d.extra
      let (r5, r6) ← wire.Reader.take r4 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a1 ← params.SIZES
        let s1 ← lift (Array.to_slice a1)
        let r7 ← wire.unpack_masked val2 s1 g.d.extra
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← session.read_folding r6
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r10 ← wire.Reader.done r9
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok
                { salt := val, path := val1, masked := val3, folding := val4 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                session.Proof (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              session.Proof (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            session.Proof (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          session.Proof (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Proof (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Proof (core.convert.FromSame Abort) residual

/-- [pingo::session::{pingo::session::Pool}::commit]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.commit_loop0_loop0.body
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
    let i ← names.CELLS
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

/-- [pingo::session::{pingo::session::Pool}::commit]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (nonce1 : glaze.nonce.Nonce) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × glaze.nonce.Nonce)
  := do
  loop
    (fun (iter1, cells1) => session.Pool.commit_loop0_loop0.body k nonce1 iter1
      cells1)
    (iter, cells)

/-- [pingo::session::{pingo::session::Pool}::commit]: loop body 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.commit_loop0_loop1.body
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

/-- [pingo::session::{pingo::session::Pool}::commit]: loop 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.commit_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (nonce1 : glaze.nonce.Nonce)
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, first1) => session.Pool.commit_loop0_loop1.body nonce1 iter1
      first1)
    (iter, first)

/-- [pingo::session::{pingo::session::Pool}::commit]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.commit_loop0.body
  (a : alloc.sync.Arc key.Group) (ready : session.Ready) (b : Std.Usize)
  (party : Std.Usize) (turn : key.Turn) (fixed : alloc.vec.Vec latent.Fixed)
  (iter : core.ops.range.Range Std.Usize) (draw : glaze.draw.Draw)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent)) (session.Ready ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) × (alloc.vec.Vec glaze.latent.Latent)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, cells, void, nonces, latents))
  | some k =>
    let twist ← latent.twist ready.tr b k party
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice latent.Fixed)
        fixed k
    let (latent1, draw1) ← latent.draw draw f twist
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I128) latent1.g { «end» := 256#usize }
    let (nonce1, draw2) ← nonce.build draw1 g turn s
    let i ← names.CELLS
    let (cells1, nonce2) ←
      session.Pool.commit_loop0_loop0 { start := 0#usize, «end» := i } cells k
        nonce1
    let v := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
    let first ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v
    let first1 ←
      session.Pool.commit_loop0_loop1 { start := 0#usize, «end» := 5#usize }
        nonce2 first
    let b1 ← latent.Twist.void twist
    let void1 ← alloc.vec.Vec.push void b1
    let latents1 ← alloc.vec.Vec.push latents latent1
    let nonces1 ← alloc.vec.Vec.push nonces first1
    ok (cont (iter1, draw2, cells1, void1, nonces1, latents1))

/-- [pingo::session::{pingo::session::Pool}::commit]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (ready : session.Ready) (b : Std.Usize) (party : Std.Usize) (turn : key.Turn)
  (fixed : alloc.vec.Vec latent.Fixed) (draw : glaze.draw.Draw)
  (cells : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (void : alloc.vec.Vec Bool)
  (nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize)))) (latents : alloc.vec.Vec glaze.latent.Latent) :
  Result (session.Ready × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Bool) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U32 256#usize)))) × (alloc.vec.Vec glaze.latent.Latent))
  := do
  loop
    (fun (iter1, draw1, cells1, void1, nonces1, latents1) =>
      session.Pool.commit_loop0.body a ready b party turn fixed iter1 draw1
      cells1 void1 nonces1 latents1)
    (iter, draw, cells, void, nonces, latents)

/-- [pingo::session::{pingo::session::Pool}::commit]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.commit
  (self : session.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (r1, pool1, r2) ← session.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.Block.Idle =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Approved _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Rooted early =>
        let r3 ← wire.Reader.done r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
          let party ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) key1.set key1.place
          let r4 ← session.turn_of key1 b
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i ← params.Row.turns g.d.row
            let i1 ← b % i
            let o ← names.slot g.d.row i1 key1.place
            let r5 ← core.option.Option.ok_or o Abort.Refused
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let a ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) early.seed
              let (fixed, salts) ←
                session.fix key1 pool1.pid b a self.layout.attempts
              let draw ← session.draws key1 pool1.pid b 5#u8 fresh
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
              let v ← names.input pool1.pid s2
              let s3 := alloc.vec.Vec.deref v
              let a3 := index_mut_back s1
              let sd := deref_mut_back a3
              let a4 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) sd
              let (cm, cells) ← names.commit s3 a4 self.layout.attempts
              let cm1 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) cm
              let cells1 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                  cells
              let latents :=
                alloc.vec.Vec.with_capacity glaze.latent.Latent
                  self.layout.attempts
              let (ready1, cells2, void, nonces, latents1) ←
                session.Pool.commit_loop0
                  { start := 0#usize, «end» := self.layout.attempts }
                  key1.group ready b party val1 fixed draw1 cells1
                  (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new
                  (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
                  256#usize)))) latents
              let s4 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
              let input ← names.input pool1.pid s4
              let s5 := alloc.vec.Vec.deref input
              let v1 ←
                seeds.Seeds.bit_sums key1.seeds s5 g.d.row.active val2
                  self.layout.attempts
              let sums ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 13#usize (zeroize.Zeroize.Blanket
                  U16.Insts.ZeroizeDefaultIsZeroes))) v1
              let i2 ← names.CELL_BYTES
              let i3 ← self.layout.attempts * i2
              let i4 ← 64#usize + i3
              let out := alloc.vec.Vec.with_capacity Std.U8 i4
              let s6 ← lift (Array.to_slice cm1)
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes)) cells2
              let s7 := alloc.vec.Vec.deref v2
              let out2 ← wire.pack s7 10#u32 out1
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  session.Block) pool1.blocks b
              let v3 :=
                index_mut_back1 (session.Block.Committed early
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
                      (session.Stage.Ready { pool1 with blocks := v3 } ready1)
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r6, { self with stage := (session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r5, { self with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r4, { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Committed _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Bound _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Proved _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Used =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := (session.Stage.Ready pool1 ready) })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::{pingo::session::Pool}::reveal]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.reveal_loop0.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (party : Std.Usize)
  (ct1 : Array Std.U8 64#usize) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i2
    let a2 ←
      session.gate
        {
          group := a,
          set := v,
          place := i,
          seeds := s,
          pairs := v1,
          turns := v2
        } i1 ct1 party i3
    let s1 ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [pingo::session::{pingo::session::Pool}::reveal]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.reveal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (party : Std.Usize)
  (ct1 : Array Std.U8 64#usize) (actives : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Pool.reveal_loop0.body a v i s v1 v2 party
      ct1 actives iter1 out1)
    (iter, out)

/-- [pingo::session::{pingo::session::Pool}::reveal]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.reveal_loop1.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I64) (i6 : Std.I64)
  (i7 : Std.I64) (i8 : Std.I64) (i9 : Std.Usize) (party : Std.Usize)
  (turn : Std.Usize) (slot : Std.Usize) (ct1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 48#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    48#usize)) (Array Std.U8 48#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    if slot <= i3
    then
      let o1 ←
        names.slot
          {
            t := i1,
            n := i2,
            f := i3,
            active := i4,
            dev1 := i5,
            dev2 := i6,
            b := i7,
            level := i8,
            chain := i9
          } turn p
      let b := core.option.Option.is_none o1
      if b
      then
        let i10 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v p
        let g ←
          session.gate
            {
              group := a,
              set := v,
              place := i,
              seeds := s,
              pairs := v1,
              turns := v2
            } p ct1 i10 party
        let i11 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v p
        let s1 ← lift (Array.to_slice g)
        let out1 ← names.cover ct1 i11 party s1 out
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) g
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [pingo::session::{pingo::session::Pool}::reveal]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.reveal_loop1
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I64) (i6 : Std.I64)
  (i7 : Std.I64) (i8 : Std.I64) (i9 : Std.Usize) (party : Std.Usize)
  (turn : Std.Usize) (slot : Std.Usize) (ct1 : Array Std.U8 64#usize)
  (out : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  loop
    (fun (iter1, out1) => session.Pool.reveal_loop1.body a v i s v1 v2 i1 i2 i3
      i4 i5 i6 i7 i8 i9 party turn slot ct1 iter1 out1)
    (iter, out)

/-- [pingo::session::{pingo::session::Pool}::reveal]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.reveal
  (self : session.Pool) (request : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (r1, pool1, r2) ← session.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
      let party ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          key1.set key1.place
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
      let o ← mldsa.hash.mu g1.public.tr ctx message
      let r3 ← core.option.Option.ok_or o Abort.Refused
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i ← params.Row.turns g.d.row
        let turn ← b % i
        let i1 ← 64#usize * g.d.row.active
        let (r4, r5) ← wire.Reader.take r2 i1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match block with
          | session.Block.Idle =>
            let (r6, r7) ← wire.Reader.array 64#usize r5
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r8 ← wire.Reader.done r7
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let ct1 ← names.content ready.tr b val1 val2 val3
                let actives ← params.Row.actives g.d.row turn
                let i2 ← g.d.row.f + 1#usize
                let i3 ← 32#usize * i2
                let out := alloc.vec.Vec.with_capacity Std.U8 i3
                let i4 ← g.d.row.f + 1#usize
                let out1 ←
                  session.Pool.reveal_loop0 { start := 0#usize, «end» := i4 }
                    key1.group key1.set key1.place key1.seeds key1.pairs
                    key1.turns party ct1 actives out
                let (_, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice session.Block)
                    pool1.blocks b
                let v := index_mut_back (session.Block.Approved ct1)
                ok (core.result.Result.Ok out1,
                  {
                    self
                      with
                      stage :=
                        (session.Stage.Ready { pool1 with blocks := v } ready)
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r9,
                  { self with stage := (session.Stage.Ready pool1 ready) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r8, { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Approved _ =>
            ok (core.result.Result.Err Abort.Refused,
              { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Rooted _ =>
            ok (core.result.Result.Err Abort.Refused,
              { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Committed early drawn =>
            let i2 ← names.CELL_BYTES
            let i3 ← self.layout.attempts * i2
            let (r6, r7) ← wire.Reader.take r5 i3
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r8 ← wire.Reader.done r7
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let o1 ← names.slot g.d.row turn key1.place
                let r9 ← core.option.Option.ok_or o1 Abort.Refused
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let i4 ← 64#usize * val4
                  let i5 ← 64#usize * val4
                  let i6 ← i5 + 64#usize
                  let s ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) val2
                      { start := i4, «end» := i6 }
                  let s1 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                      drawn.cm ()
                  let b1 ←
                    core.cmp.PartialEq.ne.trait_default
                      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
                      s s1
                  if b1
                  then
                    ok (core.result.Result.Err Abort.Refused,
                      { self with stage := (session.Stage.Ready pool1 ready) })
                  else
                    let a ← names.sum pool1.pid b val3
                    let ct1 ← names.content ready.tr b val1 val2 a
                    let out ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (Array.Insts.ZeroizeZeroize 48#usize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) drawn.sd
                    let out1 ←
                      session.Pool.reveal_loop1
                        { start := 0#usize, «end» := g.d.row.t } key1.group
                        key1.set key1.place key1.seeds key1.pairs key1.turns
                        g.d.row.t g.d.row.n g.d.row.f g.d.row.active
                        g.d.row.dev1 g.d.row.dev2 g.d.row.b g.d.row.level
                        g.d.row.chain party turn val4 ct1 out
                    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val2
                    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
                    let (_, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice session.Block)
                        pool1.blocks b
                    let s2 ← lift (Array.to_slice out1)
                    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                    let v3 :=
                      index_mut_back (session.Block.Bound early drawn
                        { ct := ct1, mu := val1, cms := v, padded := v1 })
                    ok (core.result.Result.Ok v2,
                      {
                        self
                          with
                          stage :=
                            (session.Stage.Ready
                              { pool1 with blocks := v3 }
                              ready)
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r10 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  ok (r10,
                    { self with stage := (session.Stage.Ready pool1 ready) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r9,
                  { self with stage := (session.Stage.Ready pool1 ready) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r8, { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Bound _ _ _ =>
            ok (core.result.Result.Err Abort.Refused,
              { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Scored _ _ _ _ =>
            ok (core.result.Result.Err Abort.Refused,
              { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Proved _ =>
            ok (core.result.Result.Err Abort.Refused,
              { self with stage := (session.Stage.Ready pool1 ready) })
          | session.Block.Used =>
            ok (core.result.Result.Err Abort.Refused,
              { self with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r6, { self with stage := (session.Stage.Ready pool1 ready) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r4, { self with stage := (session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := (session.Stage.Ready pool1 ready) })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::{pingo::session::Pool}::reveal_for]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.reveal_for
  (self : session.Pool) (request : Slice Std.U8) (approval : session.Approval)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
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
  then ok (core.result.Result.Err Abort.Refused, self)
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
    then ok (core.result.Result.Err Abort.Refused, self)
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
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            key1.set key1.place
        if approval.party != i
        then ok (core.result.Result.Err Abort.Refused, self)
        else
          let s6 := alloc.vec.Vec.deref approval.ctx
          let s7 := alloc.vec.Vec.deref approval.message
          session.Pool.reveal self request s6 s7

/-- [pingo::session::{pingo::session::Pool}::score]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.score_loop.body
  (v : alloc.vec.Vec session.Block) (b : Std.Usize) (early : session.Early)
  (v1 : alloc.vec.Vec latent.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec glaze.latent.Latent)
  (v4 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize))))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize)))
  (z2 : zeroize.Zeroizing (Array Std.U8 48#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (i9 : Std.I64) (i10 : Std.U16)
  (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.I128) (i14 : Std.I128)
  (i15 : Std.U32) (turn : key.Turn)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (draw : glaze.draw.Draw)
  (scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (v5 : alloc.vec.Vec Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec Std.U16) ×
    (alloc.vec.Vec Std.U8)) ((core.result.Result (alloc.vec.Vec Std.U8) Abort)
    × (alloc.vec.Vec session.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        session.Block) v b
    let v6 :=
      index_mut_back (session.Block.Scored early
        {
          fixed := v1,
          salts := z,
          void := v2,
          latents := v3,
          nonces := v4,
          sums := z1,
          sd := z2,
          cm := a
        } a1 { picks, scores, sent := v5 })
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
      let (o2, draw1) ←
        score.rounded draw
          {
            row :=
              {
                t := i,
                n := i1,
                f := i2,
                active := i3,
                dev1 := i4,
                dev2 := i5,
                b := i6,
                level := i7,
                chain := i8
              },
            b := i9,
            low := i10,
            high := i11,
            far := i12,
            half := i13,
            tolerance := i14,
            extra := i15
          } turn.shape.kappa p.c l
      let r ← core.option.Option.ok_or o2 Abort.Own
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
        let mask ← seeds.mask_of a2
        let i16 ← lift (IScalar.hcast .U16 val)
        let i17 ← lift (core.num.U16.wrapping_sub i16 mask)
        let i18 ← 1#u16 <<< params.SCORE_BITS
        let i19 ← i18 - 1#u16
        let i20 ← lift (i17 &&& i19)
        let o3 ← ct.open core.marker.CopyU16 i20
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
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (done (r1, v))

/-- [pingo::session::{pingo::session::Pool}::score]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.score_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec session.Block)
  (b : Std.Usize) (early : session.Early) (v1 : alloc.vec.Vec latent.Fixed)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec glaze.latent.Latent)
  (v4 : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
  256#usize))))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize)))
  (z2 : zeroize.Zeroizing (Array Std.U8 48#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (i9 : Std.I64) (i10 : Std.U16)
  (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.I128) (i14 : Std.I128)
  (i15 : Std.U32) (turn : key.Turn) (draw : glaze.draw.Draw)
  (picks : alloc.vec.Vec (Option glaze.steer.Pick))
  (scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (v5 : alloc.vec.Vec Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (alloc.vec.Vec
    session.Block))
  := do
  loop
    (fun (iter1, draw1, scores1, v6, out1) => session.Pool.score_loop.body v b
      early v1 z v2 v3 v4 z1 z2 a a1 i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12
      i13 i14 i15 turn picks iter1 draw1 scores1 v6 out1)
    (iter, draw, scores, v5, out)

/-- [pingo::session::{pingo::session::Pool}::score]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.score
  (self : session.Pool) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool _ready =>
    let r ← wire.Reader.new request
    let (r1, pool1, r2) ← session.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.Block.Idle =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Approved _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Rooted _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Committed _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Bound early drawn bound =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let r3 ← session.turn_of key1 b
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r4, r5) ← session.arrays 48#usize r2 g.d.row.active
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r6 ← wire.Reader.done r5
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i ← params.Row.turns g.d.row
              let i1 ← b % i
              let v ← params.Row.actives g.d.row i1
              let s := alloc.vec.Vec.deref v
              let active ← session.parties key1 s
              let s1 := alloc.vec.Vec.deref active
              let s2 := alloc.vec.Vec.deref bound.cms
              let s3 := alloc.vec.Vec.deref bound.padded
              let s4 := alloc.vec.Vec.deref val2
              let r7 ← names.open pool1.pid b s1 s2 s3 s4
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let s5 := alloc.vec.Vec.deref val3
                let s6 := alloc.vec.Vec.deref drawn.void
                let picks ← session.steer_all key1 bound.mu s5 s6
                let draw ← session.draws key1 pool1.pid b 7#u8 fresh
                let v1 :=
                  alloc.vec.Vec.with_capacity Std.I64 self.layout.attempts
                let scores ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
                    v1
                let i2 ← 2#usize * self.layout.attempts
                let out := alloc.vec.Vec.with_capacity Std.U8 i2
                let (r8, v2) ←
                  session.Pool.score_loop
                    { start := 0#usize, «end» := self.layout.attempts }
                    pool1.blocks b early drawn.fixed drawn.salts drawn.void
                    drawn.latents drawn.nonces drawn.sums drawn.sd drawn.cm
                    bound.ct g.d.row.t g.d.row.n g.d.row.f g.d.row.active
                    g.d.row.dev1 g.d.row.dev2 g.d.row.b g.d.row.level
                    g.d.row.chain g.d.b g.d.low g.d.high g.d.far g.d.half
                    g.d.tolerance g.d.extra val1 draw picks scores
                    (alloc.vec.Vec.new Std.U16) out
                ok (r8,
                  {
                    self
                      with
                      stage :=
                        (session.Stage.Ready
                          { pool1 with blocks := v2 }
                          _ready)
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r8,
                  { self with stage := (session.Stage.Ready pool1 _ready) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r7,
                { self with stage := (session.Stage.Ready pool1 _ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r6, { self with stage := (session.Stage.Ready pool1 _ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r4, { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Proved _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
      | session.Block.Used =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 _ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := (session.Stage.Ready pool1 _ready) })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::{pingo::session::Pool}::prove]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.prove
  (self : session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (r1, pool1, r2) ← session.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.Block.Idle =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Approved _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Rooted _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Committed _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Bound _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Scored early drawn ct1 scored =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let party ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            key1.set key1.place
        let r3 ← session.turn_of key1 b
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r4, r5) ← session.attempt r2 self.layout
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r6, r7) ← session.scores r5 g.d.row.active
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r8 ← wire.Reader.done r7
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i ← params.Row.turns g.d.row
                let i1 ← b % i
                let o ← names.slot g.d.row i1 key1.place
                let r9 ← core.option.Option.ok_or o Abort.Refused
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let (o1, _) ←
                    alloc.vec.Vec.swap_remove Global scored.picks val2
                  let r10 ← core.option.Option.ok_or o1 Abort.Refused
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let sent ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.U16)
                        scored.sent val2
                    let i2 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.U16) val3
                        val4
                    if i2 != sent
                    then
                      ok (core.result.Result.Err Abort.Refused,
                        { self with stage := (session.Stage.Ready pool1 ready)
                        })
                    else
                      let i3 ← b * self.layout.attempts
                      let i4 ← i3 + val2
                      let i5 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice Std.U16)
                          pool1.coins.masked i4
                      let s := alloc.vec.Vec.deref val3
                      let b1 ← names.passes g.d i5 s
                      if b1
                      then
                        let twist ← latent.twist ready.tr b val2 party
                        let matrix ← latent.Twist.matrix twist
                        let s1 ←
                          lift (Array.to_slice
                            (Array.make 2#usize [ b, party ]))
                        let v ← names.input pool1.pid s1
                        let s2 := alloc.vec.Vec.deref v
                        let s3 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeToUsizeSlice
                            Std.U8)) val5.c_tilde { «end» := names.HASH }
                        let «name» ← names.statement s2 ct1 val2 s3
                        let s4 := alloc.vec.Vec.deref «name»
                        let s5 := alloc.vec.Vec.deref matrix
                        let a ← key.Turn.kappa_half val1
                        let kappa ←
                          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize
                            128#usize (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) a
                        let fixed ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice
                            latent.Fixed) drawn.fixed val2
                        let latent1 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice
                            glaze.latent.Latent) drawn.latents val2
                        let v1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (Array.Insts.ZeroizeZeroize 13#usize
                            (zeroize.Zeroize.Blanket
                            U16.Insts.ZeroizeDefaultIsZeroes))) drawn.sums
                        let sums ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice (Array
                            Std.U16 13#usize)) v1 val2
                        let i6 ← latent.radius latent1
                        let a1 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (Array.Insts.ZeroizeZeroize 128#usize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) kappa
                        let v2 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) scored.scores
                        let i7 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexUsizeSlice Std.I64) v2
                            val2
                        let (entries, holds) ←
                          relation.entries g.d
                            {
                              «name» := s4,
                              c := val5.c,
                              rotation := s5,
                              shift := twist.shift,
                              sent
                            }
                            {
                              a := fixed.a,
                              u := fixed.u,
                              shell := latent1.shell,
                              radius := i6,
                              kappa := a1,
                              score := i7,
                              sums
                            }
                        let entries1 ←
                          zeroize.Zeroizing.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I128.Insts.ZeroizeDefaultIsZeroes)) entries
                        if holds
                        then
                          let s6 ←
                            lift (Array.to_slice
                              (Array.make 2#usize [ val2, party ]))
                          let v3 ← names.input ct1 s6
                          let s7 := alloc.vec.Vec.deref v3
                          let a2 ← params.SIZES
                          let s8 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFromUsizeSlice
                              Std.U8)) a2 { start := params.LEAF }
                          let late ←
                            seeds.Seeds.known key1.seeds session.LATE s7 s8
                              params.FOLD
                          let v4 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              I128.Insts.ZeroizeDefaultIsZeroes)) entries1
                          let s9 := alloc.vec.Vec.deref v4
                          let masked ←
                            session.masked_all fixed early.mask s9 late
                          let v5 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              I128.Insts.ZeroizeDefaultIsZeroes)) masked
                          let s10 := alloc.vec.Vec.deref v5
                          let a3 ← params.SIZES
                          let s11 ← lift (Array.to_slice a3)
                          let b2 ← wire.masked_fit s10 s11 g.d.extra
                          let b3 ← ct.open core.core.marker.CopyBool b2
                          if b3
                          then
                            let v6 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) masked
                            let s12 := alloc.vec.Vec.deref v6
                            ct.open_slice core.marker.CopyI128 s12
                            let v7 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) entries1
                            let s13 := alloc.vec.Vec.deref v7
                            let a4 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (Array.Insts.ZeroizeZeroize 128#usize
                                (zeroize.Zeroize.Blanket
                                I64.Insts.ZeroizeDefaultIsZeroes)) kappa
                            let v8 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) masked
                            let s14 := alloc.vec.Vec.deref v8
                            let s15 := alloc.vec.Vec.deref late.fields
                            let folding ←
                              relation.prove g.d
                                {
                                  «name» := s4,
                                  c := val5.c,
                                  rotation := s5,
                                  shift := twist.shift,
                                  sent
                                } s13 a4 sums s14 s15
                            let s16 := alloc.vec.Vec.deref early.nodes
                            let path ← tree.path s16 val2
                            let v9 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (Array.Insts.ZeroizeZeroize 32#usize
                                (zeroize.Zeroize.Blanket
                                U8.Insts.ZeroizeDefaultIsZeroes))) drawn.salts
                            let a5 ←
                              alloc.vec.Vec.index
                                (core.slice.index.SliceIndexUsizeSlice (Array
                                Std.U8 32#usize)) v9 val2
                            let s17 := alloc.vec.Vec.deref path
                            let v10 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I128.Insts.ZeroizeDefaultIsZeroes)) masked
                            let s18 := alloc.vec.Vec.deref v10
                            let proof ←
                              session.write_proof key1 self.layout a5 s17 s18
                                folding
                            let s19 := alloc.vec.Vec.deref proof
                            ct.open_slice core.marker.CopyU8 s19
                            let (nonce1, _) ←
                              alloc.vec.Vec.swap_remove Global drawn.nonces
                                val2
                            let v11 ←
                              alloc.vec.CloneVec.clone core.clone.CloneU8 proof
                            let (_, index_mut_back) ←
                              alloc.vec.Vec.index_mut
                                (core.slice.index.SliceIndexUsizeSlice
                                session.Block) pool1.blocks b
                            let v12 :=
                              index_mut_back (session.Block.Proved
                                {
                                  ct := ct1,
                                  k := val2,
                                  pick := val5,
                                  sent,
                                  proof := v11,
                                  shift := twist.shift,
                                  matrix,
                                  early := early.mask,
                                  late,
                                  nonce := nonce1
                                })
                            ok (core.result.Result.Ok proof,
                              {
                                self
                                  with
                                  stage :=
                                    (session.Stage.Ready
                                      { pool1 with blocks := v12 }
                                      ready)
                              })
                          else
                            ok (core.result.Result.Err Abort.Own,
                              {
                                self
                                  with
                                  stage := (session.Stage.Ready pool1 ready)
                              })
                        else
                          ok (core.result.Result.Err Abort.Own,
                            {
                              self
                                with
                                stage := (session.Stage.Ready pool1 ready)
                            })
                      else
                        ok (core.result.Result.Err Abort.Refused,
                          {
                            self
                              with
                              stage := (session.Stage.Ready pool1 ready)
                          })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r11 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                    ok (r11,
                      { self with stage := (session.Stage.Ready pool1 ready) })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r10 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  ok (r10,
                    { self with stage := (session.Stage.Ready pool1 ready) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r9,
                  { self with stage := (session.Stage.Ready pool1 ready) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r8, { self with stage := (session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r6, { self with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r4, { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Proved _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Used =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := (session.Stage.Ready pool1 ready) })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

/-- [pingo::session::point]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.point
  (d : params.Derived) (_call : session.Call) (st : relation.Statement)
  (proof : session.Proof) (masks : Slice field.Fe) (fold : Slice field.Fe)
  (kappa : Slice field.Fe) (sums : Array field.Fe 13#usize) :
  Result field.Fe
  := do
  let s := alloc.vec.Vec.deref proof.masked
  relation.point d st s proof.folding masks fold kappa sums

/-- [pingo::session::early_masks]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.early_masks
  (key1 : key.Key) (call : session.Call) (a : Std.Usize) (place : Std.Usize)
  (block : Slice Std.U8) (masks : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize)) call.ahead
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then
    let a1 ← params.SIZES
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := params.LEAF }
    let p ← seeds.Seeds.points key1.seeds place session.EARLY block s 0#usize
    let s1 := alloc.vec.Vec.deref p.ints
    alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone masks s1
  else
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        field.Fe.Insts.ZeroizeZeroize)) call.ahead
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fe)) v1 a
    let s := alloc.vec.Vec.deref v2
    alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone masks s

/-- [pingo::session::check]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.check
  (key1 : key.Key) (layout : engine.Layout) (pool : session.Rooted)
  (ready : session.Ready) (call : session.Call) (a : Std.Usize)
  (bytes : Slice Std.U8) (sums : Array field.Fe 13#usize)
  (own : Option session.Proved) :
  Result (core.result.Result field.Fe Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let i ← params.Row.turns g.d.row
  let turn ← call.b % i
  let v ← params.Row.actives g.d.row turn
  let place ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v a
  let r ← session.read_proof key1 layout bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        key1.set place
    let s ← lift (Array.to_slice (Array.make 2#usize [ call.b, i1 ]))
    let block ← names.input pool.pid s
    let s1 := alloc.vec.Vec.deref block
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I128) val.masked { «end» := params.LEAF }
    let leaf ← names.leaf s1 call.k val.salt s2
    let s3 := alloc.vec.Vec.deref block
    let s4 := alloc.vec.Vec.deref val.path
    let a1 ← tree.root s3 leaf call.k s4
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 64#usize))) ready.roots place
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 call.b
    let rooted ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 a2
    if rooted
    then
      let a3 ← params.SIZES
      let s5 ← lift (Array.to_slice a3)
      let i2 := Slice.len s5
      let v2 := alloc.vec.Vec.with_capacity field.Fe i2
      let masks ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          field.Fe.Insts.ZeroizeZeroize) v2
      let s6 := alloc.vec.Vec.deref block
      let s7 ← lift (Array.to_slice call.hash)
      let «name» ← names.statement s6 call.ct call.k s7
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool.kappa turn
      let kappa ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec field.Fe)) v3 a
      match own with
      | none =>
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            key1.set place
        let twist ← latent.twist ready.tr call.b call.k i3
        let b ← latent.Twist.void twist
        if b
        then ok (core.result.Result.Err Abort.Test)
        else
          let theirs ← latent.Twist.matrix twist
          let s8 := alloc.vec.Vec.deref block
          let (v4, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              field.Fe.Insts.ZeroizeZeroize) masks
          let v5 ← session.early_masks key1 call a place s8 v4
          let i4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) key1.set place
          let s9 ← lift (Array.to_slice (Array.make 2#usize [ call.k, i4 ]))
          let input ← names.input call.ct s9
          let s10 := alloc.vec.Vec.deref input
          let a4 ← params.SIZES
          let s11 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a4
              { start := params.LEAF }
          let late ←
            seeds.Seeds.points key1.seeds place session.LATE s10 s11
              params.FOLD
          let masks1 := deref_mut_back v5
          let (v6, deref_mut_back1) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              field.Fe.Insts.ZeroizeZeroize) masks1
          let s12 := alloc.vec.Vec.deref late.ints
          let v7 ←
            alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone v6
              s12
          let s13 := alloc.vec.Vec.deref «name»
          let s14 := alloc.vec.Vec.deref theirs
          let i5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
              call.scores a
          let masks2 := deref_mut_back1 v7
          let v8 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              field.Fe.Insts.ZeroizeZeroize) masks2
          let s15 := alloc.vec.Vec.deref v8
          let s16 := alloc.vec.Vec.deref late.fields
          let s17 := alloc.vec.Vec.deref kappa
          let f ←
            session.point g.d call
              {
                «name» := s13,
                c := call.c,
                rotation := s14,
                shift := twist.shift,
                sent := i5
              } val s15 s16 s17 sums
          ok (core.result.Result.Ok f)
      | some p =>
        if place = key1.place
        then
          let (v4, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              field.Fe.Insts.ZeroizeZeroize) masks
          let s8 := alloc.vec.Vec.deref p.early.points.ints
          let v5 ←
            alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone v4 s8
          let masks1 := deref_mut_back v5
          let (v6, deref_mut_back1) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              field.Fe.Insts.ZeroizeZeroize) masks1
          let s9 := alloc.vec.Vec.deref p.late.points.ints
          let v7 ←
            alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone v6 s9
          let s10 := alloc.vec.Vec.deref «name»
          let s11 := alloc.vec.Vec.deref p.matrix
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
              call.scores a
          let masks2 := deref_mut_back1 v7
          let v8 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              field.Fe.Insts.ZeroizeZeroize) masks2
          let s12 := alloc.vec.Vec.deref v8
          let s13 := alloc.vec.Vec.deref p.late.points.fields
          let s14 := alloc.vec.Vec.deref kappa
          let f ←
            session.point g.d call
              {
                «name» := s10,
                c := call.c,
                rotation := s11,
                shift := p.shift,
                sent := i3
              } val s12 s13 s14 sums
          ok (core.result.Result.Ok f)
        else
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) key1.set place
          let twist ← latent.twist ready.tr call.b call.k i3
          let b ← latent.Twist.void twist
          if b
          then ok (core.result.Result.Err Abort.Test)
          else
            let theirs ← latent.Twist.matrix twist
            let s8 := alloc.vec.Vec.deref block
            let (v4, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                field.Fe.Insts.ZeroizeZeroize) masks
            let v5 ← session.early_masks key1 call a place s8 v4
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) key1.set place
            let s9 ← lift (Array.to_slice (Array.make 2#usize [ call.k, i4 ]))
            let input ← names.input call.ct s9
            let s10 := alloc.vec.Vec.deref input
            let a4 ← params.SIZES
            let s11 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a4
                { start := params.LEAF }
            let late ←
              seeds.Seeds.points key1.seeds place session.LATE s10 s11
                params.FOLD
            let masks1 := deref_mut_back v5
            let (v6, deref_mut_back1) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                field.Fe.Insts.ZeroizeZeroize) masks1
            let s12 := alloc.vec.Vec.deref late.ints
            let v7 ←
              alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone v6
                s12
            let s13 := alloc.vec.Vec.deref «name»
            let s14 := alloc.vec.Vec.deref theirs
            let i5 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U16) call.scores a
            let masks2 := deref_mut_back1 v7
            let v8 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                field.Fe.Insts.ZeroizeZeroize) masks2
            let s15 := alloc.vec.Vec.deref v8
            let s16 := alloc.vec.Vec.deref late.fields
            let s17 := alloc.vec.Vec.deref kappa
            let f ←
              session.point g.d call
                {
                  «name» := s13,
                  c := call.c,
                  rotation := s14,
                  shift := twist.shift,
                  sent := i5
                } val s15 s16 s17 sums
            ok (core.result.Result.Ok f)
    else ok (core.result.Result.Err Abort.Test)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      field.Fe (core.convert.FromSame Abort) residual

/-- [pingo::session::listed_proof]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.listed_proof
  (key1 : key.Key) (layout : engine.Layout) (call : session.Call)
  (a : Std.Usize) (place : Std.Usize) (own : Option session.Proved)
  (r : wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × wire.Reader)
  := do
  match own with
  | none =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let i ← names.proof_len g.d layout
    let (r1, r2) ← wire.Reader.take r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      ok (core.result.Result.Ok v, r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, r2)
  | some p =>
    if place = key1.place
    then
      if call.k != p.k
      then ok (core.result.Result.Err Abort.Refused, r)
      else
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) call.hash ()
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
            p.pick.c_tilde { «end» := names.HASH }
        let b ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
        if b
        then ok (core.result.Result.Err Abort.Refused, r)
        else
          let i ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
              call.scores a
          if i != p.sent
          then ok (core.result.Result.Err Abort.Refused, r)
          else
            let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 p.proof
            ok (core.result.Result.Ok v, r)
    else
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
      let i ← names.proof_len g.d layout
      let (r1, r2) ← wire.Reader.take r i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
        ok (core.result.Result.Ok v, r2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, r2)

/-- [pingo::session::read_proofs]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.read_proofs_loop.body
  (key1 : key.Key) (layout : engine.Layout) (call : session.Call)
  (actives : Slice Std.Usize) (own : Option session.Proved)
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (proofs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((core.result.Result (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok proofs, r))
  | some a =>
    let i ← Slice.index_usize actives a
    let (r1, r2) ← session.listed_proof key1 layout call a i own r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let proofs1 ← alloc.vec.Vec.push proofs val
      ok (cont (iter1, r2, proofs1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (done (r3, r2))

/-- [pingo::session::read_proofs]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.read_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (layout : engine.Layout) (call : session.Call) (actives : Slice Std.Usize)
  (own : Option session.Proved) (r : wire.Reader)
  (proofs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    wire.Reader)
  := do
  loop
    (fun (iter1, r1, proofs1) => session.read_proofs_loop.body key1 layout call
      actives own iter1 r1 proofs1)
    (iter, r, proofs)

/-- [pingo::session::read_proofs]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.read_proofs
  (key1 : key.Key) (layout : engine.Layout) (call : session.Call)
  (actives : Slice Std.Usize) (own : Option session.Proved) (r : wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    wire.Reader)
  := do
  let i := Slice.len actives
  let proofs := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len actives
  session.read_proofs_loop { start := 0#usize, «end» := i1 } key1 layout call
    actives own r proofs

/-- [pingo::session::check_all]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.check_all_loop.body
  (key1 : key.Key) (layout : engine.Layout) (pool : session.Rooted)
  (ready : session.Ready) (call : session.Call)
  (proofs : Slice (alloc.vec.Vec Std.U8)) (weights : Slice field.Fe)
  (sums : Slice (Array field.Fe 13#usize)) (own : Option session.Proved)
  (iter : core.ops.range.Range Std.Usize) (delta : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe)
    ((core.result.Result Unit Abort) × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), delta))
  | some a =>
    let f ← Slice.index_usize weights a
    let v ← Slice.index_usize proofs a
    let s := alloc.vec.Vec.deref v
    let a1 ← Slice.index_usize sums a
    let r ← session.check key1 layout pool ready call a s a1 own
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f val
      let delta1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add delta f1
      ok (cont (iter1, delta1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, delta))

/-- [pingo::session::check_all]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.check_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (layout : engine.Layout) (pool : session.Rooted) (ready : session.Ready)
  (call : session.Call) (proofs : Slice (alloc.vec.Vec Std.U8))
  (weights : Slice field.Fe) (sums : Slice (Array field.Fe 13#usize))
  (own : Option session.Proved) (delta : field.Fe) :
  Result ((core.result.Result Unit Abort) × field.Fe)
  := do
  loop
    (fun (iter1, delta1) => session.check_all_loop.body key1 layout pool ready
      call proofs weights sums own iter1 delta1)
    (iter, delta)

/-- [pingo::session::check_all]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.check_all
  (key1 : key.Key) (layout : engine.Layout) (pool : session.Rooted)
  (ready : session.Ready) (call : session.Call)
  (proofs : Slice (alloc.vec.Vec Std.U8)) (weights : Slice field.Fe)
  (sums : Slice (Array field.Fe 13#usize)) (own : Option session.Proved)
  (delta : field.Fe) :
  Result ((core.result.Result Unit Abort) × field.Fe)
  := do
  let i := Slice.len proofs
  session.check_all_loop { start := 0#usize, «end» := i } key1 layout pool
    ready call proofs weights sums own delta

/-- [pingo::session::respond]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.respond_loop0.body
  (p : session.Proved) (turn : key.Turn) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) turn.share l
    let a1 ← mldsa.ring.multiply c a
    let v1 ← alloc.vec.Vec.push v a1
    let z1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z1
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v2 l
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        p.nonce
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v3 l
    let a4 ← mldsa.ring.add_assign a2 a3
    let v4 := index_mut_back a4
    let z2 := deref_mut_back1 v4
    ok (cont (iter1, z2))

/-- [pingo::session::respond]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (p : session.Proved)
  (turn : key.Turn) (c : Array Std.U32 256#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => session.respond_loop0.body p turn c iter1 z1)
    (iter, z)

/-- [pingo::session::respond]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.respond_loop1.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (actives : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some a1 =>
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a1
    if other != i
    then
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 other
      let i1 ←
        key.Key.pair
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } other
      let s1 ← lift (Array.to_slice vw)
      let s2 ← stream.one (Rust.toStr "pingo/mask") a2 i1 s1
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) z
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
      let (_, s4) ← names.shift s2 (other > i) s3
      let v4 := deref_mut_back1 s4
      let z1 := deref_mut_back v4
      ok (cont (iter1, z1))
    else ok (cont (iter1, z))

/-- [pingo::session::respond]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.respond_loop1
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (actives : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => session.respond_loop1.body a v i s v1 v2 vw actives
      iter1 z1)
    (iter, z)

/-- [pingo::session::respond]: loop body 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.respond_loop2.body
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
    let out1 ← wire.pack s 23#u32 out
    ok (cont (iter1, out1))

/-- [pingo::session::respond]: loop 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.respond_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.respond_loop2.body z iter1 out1)
    (iter, out)

/-- [pingo::session::respond]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.respond
  (key1 : key.Key) (call : session.Call) (p : session.Proved)
  (vw : Array Std.U8 64#usize) (lock : Option field.Fe)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec Std.U8))
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let r ← session.turn_of key1 call.b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← params.Row.turns g.d.row
    let i1 ← call.b % i
    let actives ← params.Row.actives g.d.row i1
    let s ← lift (Array.to_slice call.hash)
    let (c, _) ← names.challenge s
    let v := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) 5#usize
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v
    let z1 ←
      session.respond_loop0 { start := 0#usize, «end» := 5#usize } p val c z
    let i2 := alloc.vec.Vec.len actives
    let z2 ←
      session.respond_loop1 { start := 0#usize, «end» := i2 } key1.group
        key1.set key1.place key1.seeds key1.pairs key1.turns vw actives z1
    let z3 ←
      match lock with
      | none => ok z2
      | some value =>
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            key1.set key1.place
        let s1 ← names.lock vw i3 value
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) z2
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let (_, s3) ← names.shift s1 true s2
        let v2 := deref_mut_back1 s3
        ok (deref_mut_back v2)
    let out1 ←
      session.respond_loop2 { start := 0#usize, «end» := 5#usize } out z3
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, out)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop0.body
  (delta : field.Fe) (locks : seeds.Locks) (weight : field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some m =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.keys m
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.blinds m
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 delta
    let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let f4 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f3
    let v1 ← alloc.vec.Vec.push v f4
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 0:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (delta : field.Fe)
  (locks : seeds.Locks) (weight : field.Fe)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1) => session.Pool.answer_loop0.body delta locks weight
      iter1 parts1)
    (iter, parts)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop1_loop0.body
  (i : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)) × mldsa.keccak.Stream) (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some m =>
    let (pad, s1) ← hash.field s
    let f ←
      if other > i
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithAddFeFe.add f1 pad
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 pad
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v m
    let v1 := index_mut_back f
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1, s1))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 2:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) (other : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1, s1) => session.Pool.answer_loop1_loop0.body i other
      iter1 parts1 s1)
    (iter, parts, s)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop1.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some other =>
    if other != i
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 other
      let i1 ←
        key.Key.pair
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } other
      let s1 ← lift (Array.to_slice vw)
      let s2 ← stream.one (Rust.toStr "pingo/pad") a1 i1 s1
      let i2 := Slice.len keepers
      let parts1 ←
        session.Pool.answer_loop1_loop0 { start := 0#usize, «end» := i2 } i
          parts other s2
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 1:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop1
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1) => session.Pool.answer_loop1.body a v i s v1 v2 vw
      keepers iter1 parts1)
    (iter, parts)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 3:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop2.body
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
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
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v m
    let a ← field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 3:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop2
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Pool.answer_loop2.body parts iter1 out1)
    (iter, out)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 4:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop3.body
  (delta : field.Fe) (locks : seeds.Locks) (weight : field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (seeds.Locks × (zeroize.Zeroizing (alloc.vec.Vec
    field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (locks, parts))
  | some m =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.keys m
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        locks.blinds m
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 delta
    let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let f4 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f3
    let v1 ← alloc.vec.Vec.push v f4
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 4:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop3
  (iter : core.ops.range.Range Std.Usize) (delta : field.Fe)
  (locks : seeds.Locks) (weight : field.Fe)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (seeds.Locks × (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  loop
    (fun (iter1, parts1) => session.Pool.answer_loop3.body delta locks weight
      iter1 parts1)
    (iter, parts)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 6:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop4_loop0.body
  (i : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)) × mldsa.keccak.Stream) (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some m =>
    let (pad, s1) ← hash.field s
    let f ←
      if other > i
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithAddFeFe.add f1 pad
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
            parts
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            v m
        field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 pad
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v m
    let v1 := index_mut_back f
    let parts1 := deref_mut_back v1
    ok (cont (iter1, parts1, s1))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 6:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) (other : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1, s1) => session.Pool.answer_loop4_loop0.body i other
      iter1 parts1 s1)
    (iter, parts, s)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 5:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop4.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (s : seeds.Seeds) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some other =>
    if other != i
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 other
      let i1 ←
        key.Key.pair
          {
            group := a,
            set := v,
            place := i,
            seeds := s,
            pairs := v1,
            turns := v2
          } other
      let s1 ← lift (Array.to_slice vw)
      let s2 ← stream.one (Rust.toStr "pingo/pad") a1 i1 s1
      let i2 := Slice.len keepers
      let parts1 ←
        session.Pool.answer_loop4_loop0 { start := 0#usize, «end» := i2 } i
          parts other s2
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 5:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop4
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (s : seeds.Seeds)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Option key.Turn)) (vw : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, parts1) => session.Pool.answer_loop4.body a v i s v1 v2 vw
      keepers iter1 parts1)
    (iter, parts)

/-- [pingo::session::{pingo::session::Pool}::answer]: loop body 7:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop_body]
def _root_.pingo.session.Pool.answer_loop5.body
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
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
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        parts
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v m
    let a ← field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::session::{pingo::session::Pool}::answer]: loop 7:
    Source: 'glaze/shared/src/session.rs' -/
@[rust_loop]
def _root_.pingo.session.Pool.answer_loop5
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.Pool.answer_loop5.body parts iter1 out1)
    (iter, out)

/-- [pingo::session::{pingo::session::Pool}::answer]:
    Source: 'glaze/shared/src/session.rs' -/
def _root_.pingo.session.Pool.answer
  (self : session.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × session.Pool)
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  match self.stage with
  | session.Stage.Named _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Coins _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Rooted _ _ => ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Tossed _ _ _ _ =>
    ok (core.result.Result.Err Abort.Refused, self)
  | session.Stage.Ready pool ready =>
    let r ← wire.Reader.new request
    let (r1, pool1, r2) ← session.take pool r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, block) := val
      match block with
      | session.Block.Idle =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Approved ct1 =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← session.attempt r2 self.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← wire.Reader.array 48#usize r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s ← lift (Array.to_slice val2)
            let (_, a) ← names.challenge s
            let (r7, r8) ← session.scores r6 g.d.row.active
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (v, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool1.ahead b
              let (v1, v2) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                  (alloc.vec.Vec field.Fe)) v
              let z ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  field.Fe.Insts.ZeroizeZeroize)) v1
              let i ← params.Row.turns g.d.row
              let i1 ← b % i
              let actives ← params.Row.actives g.d.row i1
              let s1 := alloc.vec.Vec.deref actives
              let (r9, r10) ←
                session.read_proofs key1 self.layout
                  {
                    b,
                    k := val1,
                    ct := ct1,
                    hash := val2,
                    c := a,
                    scores := val3,
                    ahead := z
                  } s1 none r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r11 ← wire.Reader.done r10
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i2 ← b * self.layout.attempts
                  let i3 ← i2 + val1
                  let i4 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) pool1.coins.masked i3
                  let s2 := alloc.vec.Vec.deref val3
                  let b1 ← names.passes g.d i4 s2
                  if b1
                  then
                    let i5 ← 4#usize + names.HASH
                    let i6 := alloc.vec.Vec.len actives
                    let i7 ← 2#usize * i6
                    let i8 ← i5 + i7
                    let s3 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := 2#usize, «end» := i8 }
                    let s4 := alloc.vec.Vec.deref val4
                    let (vw, weights) ← names.view ct1 s3 s4
                    let s5 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
                    let v3 ← names.input pool1.pid s5
                    let s6 := alloc.vec.Vec.deref v3
                    let s7 := alloc.vec.Vec.deref actives
                    let v4 ← seeds.Seeds.bit_points key1.seeds s6 s7 val1
                    let sums ←
                      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) v4
                    let v5 := index_mut_back v2
                    let s8 := alloc.vec.Vec.deref val4
                    let s9 := alloc.vec.Vec.deref weights
                    let v6 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) sums
                    let s10 := alloc.vec.Vec.deref v6
                    let (r12, delta) ←
                      session.check_all key1 self.layout
                        { pool1 with ahead := v5 } ready
                        {
                          b,
                          k := val1,
                          ct := ct1,
                          hash := val2,
                          c := a,
                          scores := val3,
                          ahead := z
                        } s8 s9 s10 none field.Fe.ZERO
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i9 ← g.d.row.f + 1#usize
                      let keepers ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.Usize) actives { «end» := i9 }
                      let locks ← seeds.Seeds.locks key1.seeds vw keepers
                      let v7 ← seeds.lagrange g.d.row.t
                      let weight ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice field.Fe) v7
                          key1.place
                      let i10 := Slice.len keepers
                      let v8 := alloc.vec.Vec.with_capacity field.Fe i10
                      let parts ←
                        zeroize.Zeroizing.new
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) v8
                      let i11 := Slice.len keepers
                      let parts1 ←
                        session.Pool.answer_loop0
                          { start := 0#usize, «end» := i11 } delta locks weight
                          parts
                      let _ ← field.Fe.Insts.ZeroizeZeroize.zeroize delta
                      let parts2 ←
                        session.Pool.answer_loop1
                          { start := 0#usize, «end» := g.d.row.t } key1.group
                          key1.set key1.place key1.seeds key1.pairs key1.turns
                          vw keepers parts1
                      let i12 := Slice.len keepers
                      let i13 ← 32#usize * i12
                      let i14 ← names.RESPONSE
                      let i15 ← i13 + i14
                      let out := alloc.vec.Vec.with_capacity Std.U8 i15
                      let i16 := Slice.len keepers
                      let out1 ←
                        session.Pool.answer_loop2
                          { start := 0#usize, «end» := i16 } parts2 out
                      ok (core.result.Result.Ok out1,
                        {
                          self
                            with
                            stage :=
                              (session.Stage.Ready
                                { pool1 with ahead := v5 }
                                ready)
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r13 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      ok (r13,
                        {
                          self
                            with
                            stage :=
                              (session.Stage.Ready
                                { pool1 with ahead := v5 }
                                ready)
                        })
                  else
                    let v3 := index_mut_back v2
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          stage :=
                            (session.Stage.Ready
                              { pool1 with ahead := v3 }
                              ready)
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r12 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  let v3 := index_mut_back v2
                  ok (r12,
                    {
                      self
                        with
                        stage :=
                          (session.Stage.Ready
                            { pool1 with ahead := v3 }
                            ready)
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v3 := index_mut_back v2
                ok (r11,
                  {
                    self
                      with
                      stage :=
                        (session.Stage.Ready { pool1 with ahead := v3 } ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r9, { self with stage := (session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r7, { self with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r5, { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Rooted _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Committed _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Bound _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Scored _ _ _ _ =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Proved p =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let (r3, r4) ← session.attempt r2 self.layout
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r5, r6) ← wire.Reader.array 48#usize r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s ← lift (Array.to_slice val2)
            let (_, a) ← names.challenge s
            let (r7, r8) ← session.scores r6 g.d.row.active
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (v, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec (alloc.vec.Vec field.Fe))) pool1.ahead b
              let (v1, v2) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                  (alloc.vec.Vec field.Fe)) v
              let z ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  field.Fe.Insts.ZeroizeZeroize)) v1
              let i ← params.Row.turns g.d.row
              let i1 ← b % i
              let actives ← params.Row.actives g.d.row i1
              let s1 := alloc.vec.Vec.deref actives
              let (r9, r10) ←
                session.read_proofs key1 self.layout
                  {
                    b,
                    k := val1,
                    ct := p.ct,
                    hash := val2,
                    c := a,
                    scores := val3,
                    ahead := z
                  } s1 (some p) r8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r11 ← wire.Reader.done r10
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i2 ← b * self.layout.attempts
                  let i3 ← i2 + val1
                  let i4 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U16) pool1.coins.masked i3
                  let s2 := alloc.vec.Vec.deref val3
                  let b1 ← names.passes g.d i4 s2
                  if b1
                  then
                    let i5 ← 4#usize + names.HASH
                    let i6 := alloc.vec.Vec.len actives
                    let i7 ← 2#usize * i6
                    let i8 ← i5 + i7
                    let s3 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := 2#usize, «end» := i8 }
                    let s4 := alloc.vec.Vec.deref val4
                    let (vw, weights) ← names.view p.ct s3 s4
                    let s5 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
                    let v3 ← names.input pool1.pid s5
                    let s6 := alloc.vec.Vec.deref v3
                    let s7 := alloc.vec.Vec.deref actives
                    let v4 ← seeds.Seeds.bit_points key1.seeds s6 s7 val1
                    let sums ←
                      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) v4
                    let v5 := index_mut_back v2
                    let s8 := alloc.vec.Vec.deref val4
                    let s9 := alloc.vec.Vec.deref weights
                    let v6 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (Array.Insts.ZeroizeZeroize 13#usize
                        field.Fe.Insts.ZeroizeZeroize)) sums
                    let s10 := alloc.vec.Vec.deref v6
                    let (r12, delta) ←
                      session.check_all key1 self.layout
                        { pool1 with ahead := v5 } ready
                        {
                          b,
                          k := val1,
                          ct := p.ct,
                          hash := val2,
                          c := a,
                          scores := val3,
                          ahead := z
                        } s8 s9 s10 (some p) field.Fe.ZERO
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i9 ← g.d.row.f + 1#usize
                      let keepers ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeToUsizeSlice
                          Std.Usize) actives { «end» := i9 }
                      let locks ← seeds.Seeds.locks key1.seeds vw keepers
                      let v7 ← seeds.lagrange g.d.row.t
                      let weight ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice field.Fe) v7
                          key1.place
                      let i10 := Slice.len keepers
                      let v8 := alloc.vec.Vec.with_capacity field.Fe i10
                      let parts ←
                        zeroize.Zeroizing.new
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          field.Fe.Insts.ZeroizeZeroize) v8
                      let i11 := Slice.len keepers
                      let (locks1, parts1) ←
                        session.Pool.answer_loop3
                          { start := 0#usize, «end» := i11 } delta locks weight
                          parts
                      let _ ← field.Fe.Insts.ZeroizeZeroize.zeroize delta
                      let parts2 ←
                        session.Pool.answer_loop4
                          { start := 0#usize, «end» := g.d.row.t } key1.group
                          key1.set key1.place key1.seeds key1.pairs key1.turns
                          vw keepers parts1
                      let i12 := Slice.len keepers
                      let i13 ← 32#usize * i12
                      let i14 ← names.RESPONSE
                      let i15 ← i13 + i14
                      let out := alloc.vec.Vec.with_capacity Std.U8 i15
                      let i16 := Slice.len keepers
                      let out1 ←
                        session.Pool.answer_loop5
                          { start := 0#usize, «end» := i16 } parts2 out
                      let (r13, out2) ←
                        session.respond key1
                          {
                            b,
                            k := val1,
                            ct := p.ct,
                            hash := val2,
                            c := a,
                            scores := val3,
                            ahead := z
                          } p vw locks1.own out1
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r13
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        ok (core.result.Result.Ok out2,
                          {
                            self
                              with
                              stage :=
                                (session.Stage.Ready
                                  { pool1 with ahead := v5 }
                                  ready)
                          })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r14 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (alloc.vec.Vec Std.U8) (core.convert.FromSame
                            Abort) residual
                        ok (r14,
                          {
                            self
                              with
                              stage :=
                                (session.Stage.Ready
                                  { pool1 with ahead := v5 }
                                  ready)
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r13 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      ok (r13,
                        {
                          self
                            with
                            stage :=
                              (session.Stage.Ready
                                { pool1 with ahead := v5 }
                                ready)
                        })
                  else
                    let v3 := index_mut_back v2
                    ok (core.result.Result.Err Abort.Refused,
                      {
                        self
                          with
                          stage :=
                            (session.Stage.Ready
                              { pool1 with ahead := v3 }
                              ready)
                      })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r12 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  let v3 := index_mut_back v2
                  ok (r12,
                    {
                      self
                        with
                        stage :=
                          (session.Stage.Ready
                            { pool1 with ahead := v3 }
                            ready)
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                let v3 := index_mut_back v2
                ok (r11,
                  {
                    self
                      with
                      stage :=
                        (session.Stage.Ready { pool1 with ahead := v3 } ready)
                  })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r9 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r9, { self with stage := (session.Stage.Ready pool1 ready) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r7, { self with stage := (session.Stage.Ready pool1 ready) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r5, { self with stage := (session.Stage.Ready pool1 ready) })
      | session.Block.Used =>
        ok (core.result.Result.Err Abort.Refused,
          { self with stage := (session.Stage.Ready pool1 ready) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, { self with stage := (session.Stage.Ready pool1 ready) })
  | session.Stage.Ended => ok (core.result.Result.Err Abort.Refused, self)

end pingo
