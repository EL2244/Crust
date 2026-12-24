-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.Pingo.Models
import Rust.PingoHelpedAhead.Funs.Ahead
import Rust.PingoHelpedAhead.Funs.AheadBinary
import Rust.PingoHelpedAhead.Funs.AheadBlocks
import Rust.PingoHelpedAhead.Funs.AheadPowers
import Rust.PingoHelpedAhead.Funs.AheadValues
import Rust.Std.Extra.SliceVecNe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::pool::{impl core::ops::drop::Drop for glaze_helped::ahead::pool::Passed}::drop]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Passed.Insts.CoreOpsDropDrop.drop
  (self : ahead.pool.Passed) : Result ahead.pool.Passed := do
  let v ← alloc.vec.Vec.clear Global self.series
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ahead.blocks.Series.Insts.ZeroizeZeroize v
  let v2 ← alloc.vec.Vec.clear Global self.blocks
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      ahead.blocks.Block.Insts.ZeroizeZeroize v2
  ok { self with series := v1, blocks := v3 }

/-- Trait implementation: [glaze_helped::ahead::pool::{impl core::ops::drop::Drop for glaze_helped::ahead::pool::Passed}]
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.pool.Passed.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  ahead.pool.Passed := {
  drop := ahead.pool.Passed.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_helped::ahead::pool::tag]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.tag
  (p : pingo.engine.Parts) (other : Std.Usize) (pid : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (tr : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← Slice.index_usize p.set «from»
  let i1 ← Slice.index_usize p.set «to»
  let s ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let «name» ← pingo.names.input pid s
  let out := Array.repeat 32#usize 0#u8
  let s1 ← lift (Array.to_slice tr)
  let name1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «name» s1
  let s2 := alloc.vec.Vec.deref name1
  let s3 ← ahead.values.with p other (Rust.toStr "pingo/helped-echo") s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (to_slice_mut_back s5)

/-- [glaze_helped::ahead::pool::first_coins]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.first_coins_loop.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (pid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some s3 =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z
    let f ←
      ahead.values.coin { d, set := s, place := i, seeds := s1, pairs := s2 }
        pid s3
    let v1 ← alloc.vec.Vec.push v f
    let z1 := deref_mut_back v1
    ok (cont (iter1, z1))

/-- [glaze_helped::ahead::pool::first_coins]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.first_coins_loop
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (pid : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, z1) => ahead.pool.first_coins_loop.body d s i s1 s2 pid iter1
      z1)
    (iter, z)

/-- [glaze_helped::ahead::pool::first_coins]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.first_coins
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize) (series : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe series
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  ahead.pool.first_coins_loop { start := 0#usize, «end» := series } p.d 
    p.set p.place p.seeds p.pairs pid z

/-- [glaze_helped::ahead::pool::horner]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.horner_loop.body
  (all : Slice pingo.field.Fe) (x : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (value : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let f ← pingo.field.Fe.small x
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul value f
    let i1 := Slice.len all
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let f2 ← Slice.index_usize all i3
    let value1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f1 f2
    ok (cont (iter1, value1))

/-- [glaze_helped::ahead::pool::horner]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.horner_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice pingo.field.Fe)
  (x : Std.U64) (value : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, value1) => ahead.pool.horner_loop.body all x iter1 value1)
    (iter, value)

/-- [glaze_helped::ahead::pool::horner]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.horner
  (all : Slice pingo.field.Fe) (x : Std.U64) : Result pingo.field.Fe := do
  let i := Slice.len all
  ahead.pool.horner_loop { start := 0#usize, «end» := i } all x
    pingo.field.Fe.ZERO

/-- [glaze_helped::ahead::pool::add_tags]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.add_tags_loop.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (pid : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    if a != i
    then
      let a1 ←
        ahead.pool.tag { d, set := s, place := i, seeds := s1, pairs := s2 } a
          pid i a tr
      let s3 ← lift (Array.to_slice a1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::ahead::pool::add_tags]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.add_tags_loop
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (pid : Array Std.U8 64#usize)
  (tr : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.pool.add_tags_loop.body d s i s1 s2 pid tr
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::pool::add_tags]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.pool.add_tags
  (p : pingo.engine.Parts) (signers : Std.Usize) (pid : Array Std.U8 64#usize)
  (tr : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  ahead.pool.add_tags_loop { start := 0#usize, «end» := signers } p.d 
    p.set p.place p.seeds p.pairs pid tr out

/-- [glaze_helped::ahead::pool::add_deposits]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.add_deposits_loop0.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (held : ahead.values.Held) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s3 =>
    let s4 ←
      ahead.values.Held.screens held
        { d, set := s, place := i, seeds := s1, pairs := s2 } s3
    let (prime, binary) ←
      ahead.values.Held.of_series held
        { d, set := s, place := i, seeds := s1, pairs := s2 } s3 s4
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) prime
    let s5 := alloc.vec.Vec.deref v
    let v1 ← ahead.values.write s5
    let s6 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) binary
    let s7 := alloc.vec.Vec.deref v2
    let out2 ← ahead.pool.write_big s7 out1
    ok (cont (iter1, out2))

/-- [glaze_helped::ahead::pool::add_deposits]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.add_deposits_loop0
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (held : ahead.values.Held)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.pool.add_deposits_loop0.body d s i s1 s2 held
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::pool::add_deposits]: loop body 1:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.add_deposits_loop1.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (i1 : Std.Usize) (held : ahead.values.Held)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let z ←
      ahead.values.Held.of_block held
        { d, set := s, place := i, seeds := s1, pairs := s2 } b i1
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) z
    let s3 := alloc.vec.Vec.deref v
    let out1 ← ahead.pool.write_big s3 out
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::pool::add_deposits]: loop 1:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.add_deposits_loop1
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (i1 : Std.Usize)
  (held : ahead.values.Held) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.pool.add_deposits_loop1.body d s i s1 s2 i1
      held iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::pool::add_deposits]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.add_deposits
  (p : pingo.engine.Parts) (z : ahead.Sizes) (held : ahead.values.Held)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ←
    ahead.pool.add_deposits_loop0 { start := 0#usize, «end» := z.series } 
      p.d p.set p.place p.seeds p.pairs held out
  let i ← z.series * z.blocks
  ahead.pool.add_deposits_loop1 { start := 0#usize, «end» := i } p.d 
    p.set p.place p.seeds p.pairs z.attempts held out1

/-- [glaze_helped::ahead::pool::gap]: loop body 1:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.gap_loop0_loop0.body
  (tags : Slice Std.U8) (m : Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (differs : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let i1 ← Array.index_usize a i
    let i2 ← 32#usize * m
    let i3 ← i2 + i
    let i4 ← Slice.index_usize tags i3
    let i5 ← lift (i1 ^^^ i4)
    let differs1 ← lift (differs ||| i5)
    ok (cont (iter1, differs1))

/-- [glaze_helped::ahead::pool::gap]: loop 1:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.gap_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (tags : Slice Std.U8)
  (differs : Std.U8) (m : Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differs1) => ahead.pool.gap_loop0_loop0.body tags m want iter1
      differs1)
    (iter, differs)

/-- [glaze_helped::ahead::pool::gap]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.gap_loop0.body
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (pid : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize)
  (tags : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (differs : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some m =>
    let other ← if m < i
                then ok m
                else m + 1#usize
    let a ←
      ahead.pool.tag { d, set := s, place := i, seeds := s1, pairs := s2 }
        other pid other i tr
    let want ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let differs1 ←
      ahead.pool.gap_loop0_loop0 { start := 0#usize, «end» := 32#usize } tags
        differs m want
    ok (cont (iter1, differs1))

/-- [glaze_helped::ahead::pool::gap]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.gap_loop0
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : pingo.seeds.Seeds)
  (s2 : Slice (Array Std.U8 32#usize)) (pid : Array Std.U8 64#usize)
  (tr : Array Std.U8 64#usize) (tags : Slice Std.U8) (differs : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differs1) => ahead.pool.gap_loop0.body d s i s1 s2 pid tr tags
      iter1 differs1)
    (iter, differs)

/-- [glaze_helped::ahead::pool::gap]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.gap
  (p : pingo.engine.Parts) (holders : Std.Usize) (pid : Array Std.U8 64#usize)
  (tr : Array Std.U8 64#usize) (tags : Slice Std.U8) :
  Result Std.U8
  := do
  let i ← holders - 1#usize
  ahead.pool.gap_loop0 { start := 0#usize, «end» := i } p.d p.set p.place
    p.seeds p.pairs pid tr tags 0#u8

/-- [glaze_helped::ahead::pool::tops]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.tops_loop.body
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec ahead.Roots)
  (kept : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ahead.Roots) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))))
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some a =>
    let (r, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ahead.Roots) roots a
    let (v, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8
        64#usize)) r.roots
    let kept1 ← alloc.vec.Vec.push kept v
    let roots1 := index_mut_back { r with roots := v1 }
    ok (cont (iter1, roots1, kept1))

/-- [glaze_helped::ahead::pool::tops]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.tops_loop
  (iter : core.ops.range.Range Std.Usize) (roots : alloc.vec.Vec ahead.Roots)
  (kept : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, roots1, kept1) => ahead.pool.tops_loop.body iter1 roots1
      kept1)
    (iter, roots, kept)

/-- [glaze_helped::ahead::pool::tops]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.tops
  (roots : alloc.vec.Vec ahead.Roots) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let i := alloc.vec.Vec.len roots
  let kept :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U8 64#usize)) i
  let i1 := alloc.vec.Vec.len roots
  ahead.pool.tops_loop { start := 0#usize, «end» := i1 } roots kept

/-- [glaze_helped::ahead::pool::coins]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.coins
  (p : pingo.engine.Parts) (now : ahead.pool.Coin) (reply : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result ahead.pool.Coin pingo.Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  match now with
  | ahead.pool.Coin.Running e =>
    let r ← pingo.engine.Engine.step_on e p reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | pingo.engine.Next.Send e1 message =>
        let s := alloc.vec.Vec.deref message
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (core.result.Result.Ok (ahead.pool.Coin.Running e1), out1)
      | pingo.engine.Next.Pass c =>
        ok (core.result.Result.Ok (ahead.pool.Coin.Passed c), out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ahead.pool.Coin (core.convert.FromSame pingo.Abort) residual
      ok (r1, out)
  | ahead.pool.Coin.Passed _ => ok (core.result.Result.Ok now, out)

/-- [glaze_helped::ahead::pool::power]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.power
  (p : pingo.engine.Parts) (now : ahead.pool.Power) (reply : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result ahead.pool.Power pingo.Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  match now with
  | ahead.pool.Power.Running e =>
    let r ← ahead.powers.Powers.step e p reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | ahead.powers.Next.Send e1 message =>
        let s := alloc.vec.Vec.deref message
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
        ok (core.result.Result.Ok (ahead.pool.Power.Running e1), out1)
      | ahead.powers.Next.Pass v =>
        ok (core.result.Result.Ok (ahead.pool.Power.Passed v), out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ahead.pool.Power (core.convert.FromSame pingo.Abort) residual
      ok (r1, out)
  | ahead.pool.Power.Passed _ => ok (core.result.Result.Ok now, out)

/-- [glaze_helped::ahead::pool::read_all]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.read_all_loop.body
  (key1 : key.Key) (z : ahead.Sizes) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec ahead.Roots)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ahead.Roots) × Bool) ((alloc.vec.Vec ahead.Roots) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some a =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
    let v ← Slice.index_usize messages a
    let s := alloc.vec.Vec.deref v
    let r ← ahead.read_roots g.d z s
    match r with
    | core.result.Result.Ok r1 =>
      let out1 ← alloc.vec.Vec.push out r1
      ok (cont (iter1, out1, fine))
    | core.result.Result.Err _ => ok (cont (iter1, out, false))

/-- [glaze_helped::ahead::pool::read_all]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.read_all_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key) (z : ahead.Sizes)
  (messages : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec ahead.Roots)
  (fine : Bool) :
  Result ((alloc.vec.Vec ahead.Roots) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => ahead.pool.read_all_loop.body key1 z messages
      iter1 out1 fine1)
    (iter, out, fine)

/-- [glaze_helped::ahead::pool::read_all]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.read_all
  (key1 : key.Key) (z : ahead.Sizes) (messages : Slice (alloc.vec.Vec Std.U8))
  :
  Result (core.result.Result (alloc.vec.Vec ahead.Roots) pingo.Abort)
  := do
  let i := Slice.len messages
  let out := alloc.vec.Vec.with_capacity ahead.Roots i
  let i1 := Slice.len messages
  let (out1, fine) ←
    ahead.pool.read_all_loop { start := 0#usize, «end» := i1 } key1 z messages
      out true
  if fine
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err pingo.Abort.Malformed)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::name]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.name
  (key1 : alloc.sync.Arc key.Key) (request : Slice Std.U8)
  (most : Array Std.Usize 3#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (ahead.pool.Pool × (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k.group
  let forms ← rows.Plan.impl.forms g.plan
  let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k1.group
  let r ← pingo.wire.Reader.new request
  let i ← g1.d.row.t + g1.d.row.active
  let i1 ← 2#usize * i
  let (r1, r2) ← pingo.wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, r4) ← pingo.wire.Reader.array 1#usize r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let form ← Array.index_usize val 0#usize
      let (r5, r6) ← pingo.wire.Reader.number r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r7, r8) ← pingo.wire.Reader.number r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r9, r10) ← pingo.wire.Reader.number r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let r11 ← pingo.wire.Reader.done r10
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let k2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
              let s := alloc.vec.Vec.deref k2.set
              let k3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1
              let s1 := alloc.vec.Vec.deref k3.active
              let v ←
                ahead.request s s1
                  {
                    coin := (form = 2#u8),
                    series := val1,
                    blocks := val2,
                    attempts := val3
                  }
              let b ←
                Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global
                  core.cmp.PartialEqU8 request v
              if b
              then ok (core.result.Result.Err pingo.Abort.Refused)
              else
                let i2 ← lift (forms &&& form)
                if i2 = 0#u8
                then ok (core.result.Result.Err pingo.Abort.Refused)
                else
                  let b1 ←
                    ahead.Shape.fine
                      {
                        coin := (form = 2#u8),
                        series := val1,
                        blocks := val2,
                        attempts := val3
                      }
                  if b1
                  then
                    let i3 ← Array.index_usize most 0#usize
                    if val1 > i3
                    then ok (core.result.Result.Err pingo.Abort.Refused)
                    else
                      let i4 ← Array.index_usize most 1#usize
                      if val2 > i4
                      then ok (core.result.Result.Err pingo.Abort.Refused)
                      else
                        let i5 ← Array.index_usize most 2#usize
                        if val3 > i5
                        then ok (core.result.Result.Err pingo.Abort.Refused)
                        else
                          let s2 ← lift (Array.to_slice fresh)
                          let s3 ←
                            lift (Array.to_slice (Array.make 1#usize [ s2 ]))
                          let a ←
                            pingo.hash.bytes 32#usize (Rust.toStr "pingo/fresh") s3
                          let fresh1 ←
                            ct.open (Array.Insts.CoreMarkerCopy 32#usize
                              core.marker.CopyU8) a
                          let s4 ←
                            ahead.Sizes.new g1.d
                              {
                                coin := (form = 2#u8),
                                series := val1,
                                blocks := val2,
                                attempts := val3
                              }
                          let v1 ←
                            alloc.slice.Slice.to_vec core.clone.CloneU8 request
                          let s5 ← lift (Array.to_slice fresh1)
                          let v2 ←
                            alloc.slice.Slice.to_vec core.clone.CloneU8 s5
                          ok (core.result.Result.Ok
                            ({
                               key := key1,
                               z := s4,
                               stage := (ahead.pool.Stage.Named v1 fresh1)
                             }, v2))
                  else ok (core.result.Result.Err pingo.Abort.Refused)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (ahead.pool.Pool × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (ahead.pool.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (ahead.pool.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (ahead.pool.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (ahead.pool.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (ahead.pool.Pool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::signs]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.signs (self : ahead.pool.Pool) : Result Bool := do
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  ok (k.place < self.z.signers)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::start]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.start
  (self : ahead.pool.Pool) (list : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage ahead.pool.Stage.Ended
  match s with
  | ahead.pool.Stage.Named request fresh =>
    let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let «at» ← 32#usize * k.place
    let i := Slice.len list
    let i1 ← 32#usize * self.z.holders
    if i != i1
    then
      ok (core.result.Result.Err pingo.Abort.Malformed,
        { self with stage := s1 })
    else
      let i2 ← «at» + 32#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list
          { start := «at», «end» := i2 }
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
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
        let s4 := alloc.vec.Vec.deref request
        let pid ← pingo.names.pool g.kid s4 list
        let p ← session.parts key1
        let l ← ahead.Sizes.layout self.z
        let r ← pingo.engine.Engine.start_on p pid l
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (coins, out) := val
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              pingo.field.Fe.Insts.ZeroizeZeroize) (alloc.vec.Vec.new
              pingo.field.Fe)
          let (b1, out1, powers) ←
            if self.z.coin
            then
              do
              let z1 ← ahead.pool.first_coins p pid self.z.series
              let f ← ahead.values.blind p pid
              let (e, more) ← ahead.powers.Powers.start p pid f z1
              let s5 := alloc.vec.Vec.deref more
              let out2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
              ok (true, out2, ahead.pool.Power.Running e)
            else ok (false, out, ahead.pool.Power.Passed z)
          ok (core.result.Result.Ok out1,
            {
              self
                with
                z := { self.z with coin := b1 },
                stage :=
                  (ahead.pool.Stage.Engines
                    {
                      pid,
                      round := 1#usize,
                      coins := (ahead.pool.Coin.Running coins),
                      powers
                    })
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r1, { self with stage := s1 })
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ready _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::roots_due]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.roots_due (self : ahead.pool.Pool) : Result Bool := do
  match self.stage with
  | ahead.pool.Stage.Named _ _ => ok false
  | ahead.pool.Stage.Engines e =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k.group
    let i ← ahead.Sizes.rounds self.z g.d
    if e.round = i
    then ok true
    else ok false
  | ahead.pool.Stage.Rooted _ _ => ok false
  | ahead.pool.Stage.Tossed _ _ _ => ok false
  | ahead.pool.Stage.Echoed _ => ok false
  | ahead.pool.Stage.Ready _ => ok false
  | ahead.pool.Stage.Ended => ok false

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::advance]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.advance
  (self : ahead.pool.Pool) (reply : Slice Std.U8) (last : Bool) :
  Result ((core.result.Result (ahead.pool.Engines × (alloc.vec.Vec Std.U8))
    pingo.Abort) × ahead.pool.Pool)
  := do
  let due ← ahead.pool.Pool.roots_due self
  let (s, s1) := core.mem.replace self.stage ahead.pool.Stage.Ended
  match s with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Engines e =>
    if due != last
    then
      ok (core.result.Result.Err pingo.Abort.Refused,
        { self with stage := s1 })
    else
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let p ← session.parts k
      let r ← pingo.wire.Reader.new reply
      let k1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k1.group
      let (_, i) ← ahead.Sizes.of_coins self.z g.d e.round
      let (r1, r2) ← pingo.wire.Reader.take r i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (_, i1) ← ahead.Sizes.of_powers self.z e.round
        let (r3, r4) ← pingo.wire.Reader.take r2 i1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r5 ← pingo.wire.Reader.done r4
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r6, out) ←
              ahead.pool.coins p e.coins val (alloc.vec.Vec.new Std.U8)
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (r7, out1) ← ahead.pool.power p e.powers val1 out
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let i2 ← e.round + 1#usize
                ok (core.result.Result.Ok
                  ({ e with round := i2, coins := val2, powers := val3 },
                  out1), { self with stage := s1 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (ahead.pool.Engines × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame pingo.Abort) residual
                ok (r8, { self with stage := s1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (ahead.pool.Engines × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame pingo.Abort) residual
              ok (r7, { self with stage := s1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (ahead.pool.Engines × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame pingo.Abort) residual
            ok (r6, { self with stage := s1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (ahead.pool.Engines × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame pingo.Abort) residual
          ok (r5, { self with stage := s1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (ahead.pool.Engines × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame pingo.Abort) residual
        ok (r3, { self with stage := s1 })
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ready _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::engines]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.engines
  (self : ahead.pool.Pool) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let (r, self1) ← ahead.pool.Pool.advance self reply false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (e, out) := val
    ok (core.result.Result.Ok out,
      { self1 with stage := (ahead.pool.Stage.Engines e) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::root]: loop body 1:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.Pool.root_loop0_loop0.body
  (mask : pingo.seeds.Known) (fixed : alloc.vec.Vec pingo.latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  («name» : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.latent.Fixed) fixed k
    let z ← session.masked_leaf f mask
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let a1 ← pingo.names.leaf s k a s1
    let leaves1 ← alloc.vec.Vec.push leaves a1
    ok (cont (iter1, leaves1))

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::root]: loop 1:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.Pool.root_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : pingo.seeds.Known)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize))
  (fixed : alloc.vec.Vec pingo.latent.Fixed)
  (salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  («name» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, leaves1) => ahead.pool.Pool.root_loop0_loop0.body mask fixed
      salts «name» iter1 leaves1)
    (iter, leaves)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::root]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.Pool.root_loop0.body
  (a : Array Std.U8 64#usize) (fresh : Array Std.U8 32#usize) (key1 : key.Key)
  (i : Std.Usize) (party : Std.Usize) (mask : pingo.seeds.Known)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ahead.blocks.Block)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ahead.blocks.Block) × (alloc.vec.Vec (Array Std.U8 64#usize)))
    ((alloc.vec.Vec ahead.blocks.Block) × (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, leaves))
  | some b =>
    let d ← session.draws key1 a b session.DRAW_SEED fresh
    let (a1, _) ← glaze.draw.Draw.key d
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let (fixed, salts) ← session.fix key1 a b a2 i
    let s ← lift (Array.to_slice (Array.make 2#usize [ b, party ]))
    let «name» ← pingo.names.input a s
    let leaves1 ←
      ahead.pool.Pool.root_loop0_loop0 { start := 0#usize, «end» := i } mask
        leaves fixed salts «name»
    let v1 ← alloc.vec.Vec.push v (ahead.blocks.Block.Rooted z)
    ok (cont (iter1, v1, leaves1))

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::root]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.Pool.root_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec ahead.blocks.Block) (fresh : Array Std.U8 32#usize)
  (key1 : key.Key) (i : Std.Usize) (party : Std.Usize)
  (mask : pingo.seeds.Known) (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec ahead.blocks.Block) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  loop
    (fun (iter1, v1, leaves1) => ahead.pool.Pool.root_loop0.body a fresh key1 i
      party mask iter1 v1 leaves1)
    (iter, v, leaves)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::root]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.root
  (self : ahead.pool.Pool) (pool : ahead.pool.Passed) (s : Std.Usize)
  (fresh : Array Std.U8 32#usize) (out : alloc.vec.Vec Std.U8) :
  Result (ahead.pool.Passed × (alloc.vec.Vec Std.U8))
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let party ← key.Key.party k
  let p ← session.parts key1
  let mask ← ahead.values.early_known p pool.pid s
  let i ← self.z.blocks * self.z.attempts
  let leaves := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 ← s * self.z.blocks
  let i2 ← s + 1#usize
  let i3 ← i2 * self.z.blocks
  let (v, leaves1) ←
    ahead.pool.Pool.root_loop0 { start := i1, «end» := i3 } pool.pid
      pool.blocks fresh key1 self.z.attempts party mask leaves
  let s1 := alloc.vec.Vec.deref leaves1
  ct.open_slice (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, party ]))
  let v1 ← pingo.names.input pool.pid s2
  let s3 := alloc.vec.Vec.deref v1
  let s4 := alloc.vec.Vec.deref leaves1
  let nodes ← pingo.tree.build s3 s4
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) nodes 1#usize
  let s5 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
  let v2 ←
    alloc.vec.Vec.push pool.series (ahead.blocks.Series.Open (mask, nodes)
      none)
  ok ({ pool with series := v2, blocks := v }, out1)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::mask_kappa]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.Pool.mask_kappa_loop.body
  (mask : pingo.seeds.Known)
  (own : zeroize.Zeroizing (Array Std.I64 128#usize))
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

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::mask_kappa]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.Pool.mask_kappa_loop
  (iter : core.ops.range.Range Std.Usize) (mask : pingo.seeds.Known)
  (own : zeroize.Zeroizing (Array Std.I64 128#usize))
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, masked1) => ahead.pool.Pool.mask_kappa_loop.body mask own
      iter1 masked1)
    (iter, masked)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::mask_kappa]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.mask_kappa
  (self : ahead.pool.Pool) (pid : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global k.group
  let p ← session.parts key1
  let mask ← ahead.values.kappa_known p pid
  let r ← session.own_kappa key1 0#usize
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
    let masked1 ←
      ahead.pool.Pool.mask_kappa_loop { start := 0#usize, «end» := i1 } mask
        own masked
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s2 := alloc.vec.Vec.deref v1
    let s3 ← lift (Array.to_slice pingo.names.KAPPA_SIZES)
    let b ← pingo.wire.masked_fit s2 s3 g.d.extra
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
      let s6 ← lift (Array.to_slice pingo.names.KAPPA_SIZES)
      let out1 ← pingo.wire.pack_masked s5 s6 g.d.extra out
      ok (core.result.Result.Ok (), out1)
    else ok (core.result.Result.Err pingo.Abort.Own, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, out)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::roots]: loop body 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.pool.Pool.roots_loop.body
  (a : alloc.sync.Arc key.Key) (b : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (s : ahead.pool.Stage)
  (fresh : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (pool : ahead.pool.Passed) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.pool.Passed ×
    (alloc.vec.Vec Std.U8)) (ahead.pool.Passed × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pool, out))
  | some s1 =>
    let (pool1, out1) ←
      ahead.pool.Pool.root
        {
          key := a,
          z :=
            {
              coin := b,
              series := i,
              blocks := i1,
              attempts := i2,
              holders := i3,
              signers := i4
            },
          stage := s
        } pool s1 fresh out
    ok (cont (iter1, pool1, out1))

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::roots]: loop 0:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.pool.Pool.roots_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Key)
  (b : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (s : ahead.pool.Stage) (fresh : Array Std.U8 32#usize)
  (pool : ahead.pool.Passed) (out : alloc.vec.Vec Std.U8) :
  Result (ahead.pool.Passed × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, pool1, out1) => ahead.pool.Pool.roots_loop.body a b i i1 i2 i3
      i4 s fresh iter1 pool1 out1)
    (iter, pool, out)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::roots]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.roots
  (self : ahead.pool.Pool) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let (r, self1) ← ahead.pool.Pool.advance self reply true
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (e, _) := val
    match e.coins with
    | ahead.pool.Coin.Running _ =>
      ok (core.result.Result.Err pingo.Abort.Refused, self1)
    | ahead.pool.Coin.Passed coins =>
      match e.powers with
      | ahead.pool.Power.Running _ =>
        ok (core.result.Result.Err pingo.Abort.Refused, self1)
      | ahead.pool.Power.Passed powers =>
        let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.key
        let p ← session.parts k
        let held ← ahead.values.Held.new p e.pid self1.z powers
        let b ← ahead.pool.Pool.signs self1
        if b
        then
          let (r1, out) ←
            ahead.pool.Pool.mask_kappa self1 e.pid (alloc.vec.Vec.new Std.U8)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v :=
              alloc.vec.Vec.with_capacity ahead.blocks.Series self1.z.series
            let l ← ahead.Sizes.layout self1.z
            let v1 := alloc.vec.Vec.with_capacity ahead.blocks.Block l.blocks
            let (pool, out1) ←
              ahead.pool.Pool.roots_loop
                { start := 0#usize, «end» := self1.z.series } self1.key
                self1.z.coin self1.z.series self1.z.blocks self1.z.attempts
                self1.z.holders self1.z.signers self1.stage fresh
                { pid := e.pid, coins, held, series := v, blocks := v1 } out
            let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 out1
            ok (core.result.Result.Ok out1,
              { self1 with stage := (ahead.pool.Stage.Rooted pool v2) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r2, self1)
        else
          let v ←
            alloc.vec.CloneVec.clone core.clone.CloneU8 (alloc.vec.Vec.new
              Std.U8)
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
            {
              self1
                with
                stage :=
                  (ahead.pool.Stage.Rooted
                    {
                      pid := e.pid,
                      coins,
                      held,
                      series := (alloc.vec.Vec.new ahead.blocks.Series),
                      blocks := (alloc.vec.Vec.new ahead.blocks.Block)
                    }
                    v)
            })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::toss]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.toss
  (self : ahead.pool.Pool) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage ahead.pool.Stage.Ended
  match s with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Rooted pool own =>
    let key1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let r ← pingo.wire.Reader.new request
    let b ← ahead.pool.Pool.signs { self with stage := s1 }
    if b
    then
      let s2 := alloc.vec.Vec.deref own
      let (r1, r2) ← ahead.blocks.listed self.z key1.place s2 r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r3 ← pingo.wire.Reader.done r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s3 := alloc.vec.Vec.deref val
          let r4 ← ahead.pool.read_all key1 self.z s3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s4 := alloc.vec.Vec.deref val
            let digest ← pingo.names.list pool.pid s4
            let lst ← ahead.list pool.pid digest
            let s5 ← lift (Array.to_slice lst)
            let f ← pingo.seeds.Seeds.common key1.seeds (Rust.toStr "pingo/toss") s5
            let point ← ct.open pingo.field.Fe.Insts.CoreMarkerCopy f
            let a ← pingo.field.Fe.encode point
            let s6 ← lift (Array.to_slice a)
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
            ok (core.result.Result.Ok v,
              {
                self
                  with
                  stage := (ahead.pool.Stage.Tossed pool (lst, point) val1)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                residual
            ok (r5, { self with stage := s1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r4, { self with stage := s1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r3, { self with stage := s1 })
    else
      let (r1, r2) ← pingo.wire.Reader.array 64#usize r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r3 ← pingo.wire.Reader.done r2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let lst ← ahead.list pool.pid val
          let s2 ← lift (Array.to_slice lst)
          let f ← pingo.seeds.Seeds.common key1.seeds (Rust.toStr "pingo/toss") s2
          let point ← ct.open pingo.field.Fe.Insts.CoreMarkerCopy f
          let a ← pingo.field.Fe.encode point
          let s3 ← lift (Array.to_slice a)
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
          ok (core.result.Result.Ok v,
            {
              self
                with
                stage :=
                  (ahead.pool.Stage.Tossed
                    pool
                    (lst,
                    point)
                    (alloc.vec.Vec.new
                    ahead.Roots))
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          ok (r4, { self with stage := s1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r3, { self with stage := s1 })
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ready _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::echo_len]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.echo_len (self : ahead.pool.Pool) : Result Std.Usize := do
  let b ← ahead.pool.Pool.signs self
  if b
  then 32#usize * self.z.signers
  else
    let i ← 32#usize * self.z.signers
    let i1 ← ahead.Sizes.deposits self.z
    i + i1

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::echo]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.echo
  (self : ahead.pool.Pool) (coefficients : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.pool.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage ahead.pool.Stage.Ended
  match s with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Tossed pool toss roots =>
    let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
    let p ← session.parts k
    let r ← ahead.values.read coefficients self.z.signers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let i ← lift (UScalar.cast .U64 p.place)
      let i1 ← i + 1#u64
      let value ← ahead.pool.horner s2 i1
      let (a, f) := toss
      let b ←
        core.cmp.PartialEq.ne.trait_default
          pingo.field.Fe.Insts.CoreCmpPartialEqFe value f
      if b
      then
        ok (core.result.Result.Err pingo.Abort.Test, { self with stage := s1 })
      else
        let tr ← pingo.names.turn a pool.coins coefficients
        let i2 ← ahead.pool.Pool.echo_len { self with stage := s1 }
        let out := alloc.vec.Vec.with_capacity Std.U8 i2
        let out1 ← ahead.pool.add_tags p self.z.signers pool.pid tr out
        let s3 := alloc.vec.Vec.deref out1
        ct.open_slice core.marker.CopyU8 s3
        let (one, twin) ← ahead.values.Held.of_pool pool.held p
        let b1 ← ahead.pool.Pool.signs { self with stage := s1 }
        if b1
        then
          let s4 := alloc.vec.Vec.deref roots
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              pingo.field.Fe.Insts.ZeroizeZeroize) one
          let s5 := alloc.vec.Vec.deref v
          let v1 ← ahead.kappas s4 s5
          let kappa ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              pingo.field.Fe.Insts.ZeroizeZeroize) v1
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              pingo.field.Fe.Insts.ZeroizeZeroize) one
          let f1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              pingo.field.Fe) v2 0#usize
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array
              pingo.field.Fe 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let one1 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              pingo.field.Fe.Insts.ZeroizeZeroize) ret
          let v3 ← ahead.pool.tops roots
          ok (core.result.Result.Ok out1,
            {
              self
                with
                stage :=
                  (ahead.pool.Stage.Echoed
                    { pool, tr, roots := v3, one := one1, twin, kappa })
            })
        else
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              pingo.field.Fe.Insts.ZeroizeZeroize) one
          let s4 := alloc.vec.Vec.deref v
          let v1 ← ahead.values.write s4
          let s5 := alloc.vec.Vec.deref v1
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              ahead.binary.Big.Insts.ZeroizeZeroize) twin
          let s6 := alloc.vec.Vec.deref v2
          let out3 ← ahead.pool.write_big s6 out2
          let out4 ← ahead.pool.add_deposits p self.z pool.held out3
          ok (core.result.Result.Ok out4, { self with stage := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r1, { self with stage := s1 })
  | ahead.pool.Stage.Echoed _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ready _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

/-- [glaze_helped::ahead::pool::{glaze_helped::ahead::pool::Pool}::ready]:
    Source: 'glaze/helped/src/ahead/pool.rs' -/
def _root_.glaze_helped.ahead.pool.Pool.ready
  (self : ahead.pool.Pool) (tags : Slice Std.U8) :
  Result ((core.result.Result Unit pingo.Abort) × ahead.pool.Pool)
  := do
  let (s, s1) := core.mem.replace self.stage ahead.pool.Stage.Ended
  match s with
  | ahead.pool.Stage.Named _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Engines _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Rooted _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Tossed _ _ _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Echoed ready =>
    let i := Slice.len tags
    let i1 ← self.z.holders - 1#usize
    let i2 ← 32#usize * i1
    if i != i2
    then
      ok (core.result.Result.Err pingo.Abort.Malformed,
        { self with stage := s1 })
    else
      let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.key
      let p ← session.parts k
      let differs ←
        ahead.pool.gap p self.z.holders ready.pool.pid ready.tr tags
      let i3 ← core.hint.black_box differs
      let wrong ← ct.open core.core.marker.CopyBool (i3 != 0#u8)
      if wrong
      then
        ok (core.result.Result.Err pingo.Abort.Test, { self with stage := s1 })
      else
        ok (core.result.Result.Ok (),
          { self with stage := (ahead.pool.Stage.Ready ready) })
  | ahead.pool.Stage.Ready _ =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })
  | ahead.pool.Stage.Ended =>
    ok (core.result.Result.Err pingo.Abort.Refused, { self with stage := s1 })

end glaze_helped
