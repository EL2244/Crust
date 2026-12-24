-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProver.Types
import Rust.GlazeProver.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- [glaze_proof::relation::set]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.set
  (l : relation.Layout) (w : Slice (alloc.vec.Vec field.Fp))
  (block : Std.Usize) (i : Std.Usize) (x : field.Fp) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  let (r, c) ← relation.Layout.at l block i
  let (v, index_mut_back) ← Slice.index_mut_usize w r
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp) v
      c
  let v1 := index_mut_back1 x
  ok (index_mut_back v1)

/-- [glaze_proof::relation::put_digits]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_digits_loop.body
  (l : relation.Layout) (block : Std.Usize) («from» : Std.Usize)
  (ds : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (w : Slice (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp))) (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i ← «from» + k
    let i1 ← Slice.index_usize ds k
    let f ← field.Fp.from_i64 i1
    let w1 ← relation.set l w block i f
    ok (cont (iter1, w1))

/-- [glaze_proof::relation::put_digits]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_digits_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (w : Slice (alloc.vec.Vec field.Fp)) (block : Std.Usize) («from» : Std.Usize)
  (ds : Slice Std.I64) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.put_digits_loop.body l block «from» ds iter1
      w1)
    (iter, w)

/-- [glaze_proof::relation::put_digits]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.put_digits
  (l : relation.Layout) (w : Slice (alloc.vec.Vec field.Fp))
  (block : Std.Usize) («from» : Std.Usize) (ds : Slice Std.I64) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len ds
  relation.put_digits_loop { start := 0#usize, «end» := i } l w block «from» ds

/-- [glaze_proof::relation::size]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.size (x : Std.I64) : Result Std.I64 := do
  let s ← field.negative x
  let i ← lift (x ^^^ s)
  i - s

/-- [glaze_proof::relation::balanced]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.balanced_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (y : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64)) × Std.U64) (zeroize.Zeroizing (alloc.vec.Vec
    Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let up ← field.quotient y 9#u64
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) v
    let i ← 9#u64 * up
    let i1 ← y - i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← i2 - 4#i64
    let v2 ← alloc.vec.Vec.push v1 i3
    let v3 := deref_mut_back v2
    ok (cont (iter1, v3, up))

/-- [glaze_proof::relation::balanced]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.balanced_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (y : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, v1, y1) => relation.balanced_loop.body iter1 v1 y1)
    (iter, v, y)

/-- [glaze_proof::relation::balanced]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.balanced
  (x : Std.I64) (m : Std.Usize) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let i ← relation.size x
  let i1 ← relation.half m
  let b ← ct.open core.core.marker.CopyBool (i > i1)
  if b
  then ok none
  else
    let v := alloc.vec.Vec.with_capacity Std.I64 m
    let v1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
    let i2 ← relation.half m
    let i3 ← x + i2
    let y ← lift (IScalar.hcast .U64 i3)
    let v2 ← relation.balanced_loop { start := 0#usize, «end» := m } v1 y
    ok (some v2)

/-- [glaze_proof::relation::{glaze_proof::relation::Layout}::key_rows]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Layout.key_rows
  (self : relation.Layout) : Result (core.ops.range.Range Std.Usize) := do
  let i ← Array.index_usize self.first relation.KV
  let i1 ← Array.index_usize self.first relation.DIGITS
  ok { start := i, «end» := i1 }

/-- [glaze_proof::relation::key_rows]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.key_rows_loop0_loop0.body
  (i : Std.Usize) (m : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 10#usize)
  (a1 : Array Std.Usize 10#usize) (i4 : Std.Usize)
  (kappa : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some t =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) w
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i5 ← Array.index_usize kappa t
    let i6 ← lift (IScalar.cast .I64 i5)
    let f ← field.Fp.from_i64 i6
    let s1 ←
      relation.set
        {
          s := i,
          kappa_digits := m,
          slack_digits := i1,
          key_digits := i2,
          digits := i3,
          first := a,
          count := a1,
          rows := i4
        } s relation.KV t f
    let v1 := deref_mut_back1 s1
    let w1 := deref_mut_back v1
    ok (cont (iter1, w1))

/-- [glaze_proof::relation::key_rows]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.key_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (m : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 10#usize) (a1 : Array Std.Usize 10#usize)
  (i4 : Std.Usize) (kappa : Array Std.I32 128#usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, w1) => relation.key_rows_loop0_loop0.body i m i1 i2 i3 a a1 i4
      kappa iter1 w1)
    (iter, w)

/-- [glaze_proof::relation::key_rows]: loop body 2:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.key_rows_loop0_loop1.body
  (w : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (iter : core.ops.range.Range Std.Usize)
  (key : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some r =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) key
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) w
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v1 r
    let v3 ← alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v2
    let v4 ← alloc.vec.Vec.push v v3
    let key1 := deref_mut_back v4
    ok (cont (iter1, key1))

/-- [glaze_proof::relation::key_rows]: loop 2:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.key_rows_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (key : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, key1) => relation.key_rows_loop0_loop1.body w iter1 key1)
    (iter, key)

/-- [glaze_proof::relation::key_rows]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.key_rows_loop0.body
  (i : Std.Usize) (m : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 10#usize)
  (a1 : Array Std.Usize 10#usize) (i4 : Std.Usize)
  (kappa : Array Std.I32 128#usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (iter : core.ops.range.Range Std.Usize)
  (ds : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (core.result.Result (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) relation.Unfit))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let w1 ←
      relation.key_rows_loop0_loop0 { start := 0#usize, «end» := relation.NK }
        i m i1 i2 i3 a a1 i4 kappa w
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) w1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) ds
    let s1 := alloc.vec.Vec.deref v1
    let s2 ←
      relation.put_digits
        {
          s := i,
          kappa_digits := m,
          slack_digits := i1,
          key_digits := i2,
          digits := i3,
          first := a,
          count := a1,
          rows := i4
        } s relation.KD 0#usize s1
    let i5 ← Array.index_usize a1 relation.KV
    let i6 ← Array.index_usize a1 relation.KD
    let i7 ← i5 + i6
    let v2 := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i7
    let key ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes))) v2
    let iter2 ←
      relation.Layout.key_rows
        {
          s := i,
          kappa_digits := m,
          slack_digits := i1,
          key_digits := i2,
          digits := i3,
          first := a,
          count := a1,
          rows := i4
        }
    let v3 := deref_mut_back1 s2
    let w2 := deref_mut_back v3
    let key1 ← relation.key_rows_loop0_loop1 iter2 w2 key
    ok (done (core.result.Result.Ok key1))
  | some t =>
    let m1 ← if t = 0#usize
             then ok relation.K0_DIGITS
             else ok m
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) ds
    let i5 ← Array.index_usize kappa t
    let i6 ← lift (IScalar.cast .I64 i5)
    let o1 ← relation.balanced i6 m1
    let r ← core.option.Option.ok_or o1 relation.Unfit.Range
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) val
      let s := alloc.vec.Vec.deref v1
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI64 v s
      let ds1 := deref_mut_back v2
      ok (cont (iter1, ds1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
          (core.convert.FromSame relation.Unfit) residual
      ok (done r1)

/-- [glaze_proof::relation::key_rows]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.key_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (m : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 10#usize) (a1 : Array Std.Usize 10#usize)
  (i4 : Std.Usize) (kappa : Array Std.I32 128#usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (ds : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    field.Fp))) relation.Unfit)
  := do
  loop
    (fun (iter1, ds1) => relation.key_rows_loop0.body i m i1 i2 i3 a a1 i4
      kappa w iter1 ds1)
    (iter, ds)

/-- [glaze_proof::relation::key_rows]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.key_rows
  (l : relation.Layout) (kappa : Array Std.I32 128#usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    field.Fp))) relation.Unfit)
  := do
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO l.s
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v l.rows
  let w ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v1
  let v2 := alloc.vec.Vec.with_capacity Std.I64 l.key_digits
  let ds ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v2
  relation.key_rows_loop0 { start := 0#usize, «end» := relation.NK } 
    l.s l.kappa_digits l.slack_digits l.key_digits l.digits l.first l.count
    l.rows kappa w ds

/-- [glaze_proof::relation::{glaze_proof::relation::Pre}::entries]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.Pre.entries_loop0_loop0.body
  (t : Std.Usize) (ds : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) ds
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 k
    let f ← field.Fp.from_i64 i
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let i1 ← k * relation.NA
    let i2 ← i1 + t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 i2
    let v3 := index_mut_back f
    let v4 := deref_mut_back v3
    ok (cont (iter1, v4))

/-- [glaze_proof::relation::{glaze_proof::relation::Pre}::entries]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.Pre.entries_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) (t : Std.Usize)
  (ds : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, v1) => relation.Pre.entries_loop0_loop0.body t ds iter1 v1)
    (iter, v)

/-- [glaze_proof::relation::{glaze_proof::relation::Pre}::entries]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.Pre.entries_loop0.body
  (self : relation.Pre) (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fp))) (core.result.Result (zeroize.Zeroizing
    (alloc.vec.Vec field.Fp)) relation.Unfit))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let i ← relation.A_DIGITS * relation.NA
    let v2 ← alloc.vec.Vec.truncate Global v1 i
    let v3 := deref_mut_back v2
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) v3
    let i1 ← lift (UScalar.cast .U64 self.index)
    let f ← field.Fp.new i1
    let v5 ← alloc.vec.Vec.push v4 f
    let v6 := deref_mut_back1 v5
    let (v7, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) v6
    let i2 ← lift (UScalar.cast .U64 self.index_top)
    let f1 ← field.Fp.new i2
    let v8 ← alloc.vec.Vec.push v7 f1
    let v9 := deref_mut_back2 v8
    let (v10, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) v9
    let v11 ← alloc.vec.Vec.push v10 self.e
    let v12 := deref_mut_back3 v11
    let (v13, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) v12
    let s ← lift (Array.to_slice self.mu)
    let v14 ←
      alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v13 s
    let v15 := deref_mut_back4 v14
    ok (done (core.result.Result.Ok v15))
  | some t =>
    let i ← Array.index_usize self.a t
    let i1 ← lift (IScalar.cast .I64 i)
    let o1 ← relation.balanced i1 relation.A_DIGITS
    let r ← core.option.Option.ok_or o1 relation.Unfit.Range
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v1 ←
        relation.Pre.entries_loop0_loop0
          { start := 0#usize, «end» := relation.A_DIGITS } v t val
      ok (cont (iter1, v1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec field.Fp)) (core.convert.FromSame
          relation.Unfit) residual
      ok (done r1)

/-- [glaze_proof::relation::{glaze_proof::relation::Pre}::entries]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.Pre.entries_loop0
  (iter : core.ops.range.Range Std.Usize) (self : relation.Pre)
  (v : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec field.Fp))
    relation.Unfit)
  := do
  loop
    (fun (iter1, v1) => relation.Pre.entries_loop0.body self iter1 v1)
    (iter, v)

/-- [glaze_proof::relation::{glaze_proof::relation::Pre}::entries]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.Pre.entries
  (self : relation.Pre) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec field.Fp))
    relation.Unfit)
  := do
  let i ← relation.LEAF
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i
  let v1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  relation.Pre.entries_loop0 { start := 0#usize, «end» := relation.NA } self v1

/-- [glaze_proof::relation::times_a]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.times_a_loop.body
  (rotation : Slice Std.I16) (t : Std.Usize) (a : Array Std.I32 257#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← t * relation.NA
    let i2 ← i1 + i
    let i3 ← Slice.index_usize rotation i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← Array.index_usize a i
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← i4 * i6
    let acc1 ← acc + i7
    ok (cont (iter1, acc1))

/-- [glaze_proof::relation::times_a]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.times_a_loop
  (iter : core.ops.range.Range Std.Usize) (rotation : Slice Std.I16)
  (t : Std.Usize) (a : Array Std.I32 257#usize) (acc : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, acc1) => relation.times_a_loop.body rotation t a iter1 acc1)
    (iter, acc)

/-- [glaze_proof::relation::times_a]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.times_a
  (rotation : Slice Std.I16) (t : Std.Usize) (a : Array Std.I32 257#usize) :
  Result Std.I64
  := do
  relation.times_a_loop { start := 0#usize, «end» := relation.NA } rotation t a
    0#i64

/-- [glaze_proof::relation::put_rotated]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_rotated_loop.body
  (l : relation.Layout) (rotation : Slice Std.I16)
  (a : Array Std.I32 257#usize) (k : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  (ip : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp)) × Std.I64) (Std.I64 × (Slice (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ip, w))
  | some t =>
    let acc ← relation.times_a rotation t a
    let f ← field.Fp.from_i64 acc
    let w1 ← relation.set l w relation.FB t f
    let i ← Slice.index_usize k t
    let i1 ← acc * i
    let ip1 ← ip + i1
    ok (cont (iter1, w1, ip1))

/-- [glaze_proof::relation::put_rotated]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_rotated_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (w : Slice (alloc.vec.Vec field.Fp)) (rotation : Slice Std.I16)
  (a : Array Std.I32 257#usize) (k : Slice Std.I64) (ip : Std.I64) :
  Result (Std.I64 × (Slice (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, w1, ip1) => relation.put_rotated_loop.body l rotation a k
      iter1 w1 ip1)
    (iter, w, ip)

/-- [glaze_proof::relation::put_rotated]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.put_rotated
  (l : relation.Layout) (w : Slice (alloc.vec.Vec field.Fp))
  (rotation : Slice Std.I16) (a : Array Std.I32 257#usize) (k : Slice Std.I64)
  :
  Result (Std.I64 × (Slice (alloc.vec.Vec field.Fp)))
  := do
  relation.put_rotated_loop { start := 0#usize, «end» := 257#usize } l w
    rotation a k 0#i64

/-- [glaze_proof::relation::times_kappa]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.times_kappa_loop.body
  (row : Array Std.I64 128#usize) (kappa : Array Std.I32 128#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some j =>
    let i ← Array.index_usize row j
    let i1 ← Array.index_usize kappa j
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← i * i2
    let acc1 ← acc + i3
    ok (cont (iter1, acc1))

/-- [glaze_proof::relation::times_kappa]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.times_kappa_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.I64 128#usize)
  (kappa : Array Std.I32 128#usize) (acc : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, acc1) => relation.times_kappa_loop.body row kappa iter1 acc1)
    (iter, acc)

/-- [glaze_proof::relation::times_kappa]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.times_kappa
  (row : Array Std.I64 128#usize) (kappa : Array Std.I32 128#usize) :
  Result Std.I64
  := do
  relation.times_kappa_loop { start := 0#usize, «end» := relation.NK } row
    kappa 0#i64

/-- [glaze_proof::relation::put_product]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_product_loop.body
  (l : relation.Layout) (kappa : Array Std.I32 128#usize)
  (kc : alloc.vec.Vec (Array Std.I64 128#usize))
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  (k : Slice Std.I64) (kk : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp)) × (Slice Std.I64) × Std.I128) (Std.I128 × (Slice (alloc.vec.Vec
    field.Fp)) × (Slice Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kk, w, k))
  | some t =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        128#usize)) kc t
    let acc ← relation.times_kappa a kappa
    let s ← Slice.update k t acc
    let i ← lift (IScalar.cast .I128 acc)
    let i1 ← lift (IScalar.cast .I128 acc)
    let i2 ← i * i1
    let kk1 ← kk + i2
    let f ← field.Fp.from_i64 acc
    let w1 ← relation.set l w relation.KB t f
    ok (cont (iter1, w1, s, kk1))

/-- [glaze_proof::relation::put_product]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_product_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (w : Slice (alloc.vec.Vec field.Fp)) (k : Slice Std.I64)
  (kappa : Array Std.I32 128#usize)
  (kc : alloc.vec.Vec (Array Std.I64 128#usize)) (kk : Std.I128) :
  Result (Std.I128 × (Slice (alloc.vec.Vec field.Fp)) × (Slice Std.I64))
  := do
  loop
    (fun (iter1, w1, k1, kk1) => relation.put_product_loop.body l kappa kc
      iter1 w1 k1 kk1)
    (iter, w, k, kk)

/-- [glaze_proof::relation::put_product]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.put_product
  (l : relation.Layout) (w : Slice (alloc.vec.Vec field.Fp))
  (k : Slice Std.I64) (c : Array Std.I8 256#usize)
  (kappa : Array Std.I32 128#usize) :
  Result (Std.I128 × (Slice (alloc.vec.Vec field.Fp)) × (Slice Std.I64))
  := do
  let kc ← relation.kappa_c c
  relation.put_product_loop { start := 0#usize, «end» := 256#usize } l w k
    kappa kc 0#i128

/-- [glaze_proof::relation::equal]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.equal (a : Std.Usize) (b : Std.Usize) : Result Std.I64 := do
  let i ← lift (a ^^^ b)
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 - 1#i64
  let i3 ← field.negative i2
  ok (i3 &&& 1#i64)

/-- [glaze_proof::relation::put_shell]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_shell_loop.body
  (l : relation.Layout) (low : Array Std.U32 63#usize)
  (high : Array Std.U32 63#usize) (t : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  (lo : Std.I64) (hi : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp)) × Std.I64 × Std.I64) ((Slice (alloc.vec.Vec field.Fp)) × Std.I64
    × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, lo, hi))
  | some i =>
    let j ← relation.equal i t
    let j2 ← relation.equal i u
    let i1 ← relation.SHELLS - 1#usize
    let low_part ← if i < i1
                   then ok j
                   else ok 0#i64
    let i2 ← relation.SHELLS - 1#usize
    let i3 ← relation.equal t i2
    let h ← lift (i3 &&& j2)
    let f ← field.Fp.from_i64 j
    let w1 ← relation.set l w relation.JB i f
    let f1 ← field.Fp.from_i64 j2
    let w2 ← relation.set l w1 relation.JT i f1
    let f2 ← field.Fp.from_i64 h
    let w3 ← relation.set l w2 relation.HB i f2
    let i4 ← Array.index_usize low i
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← low_part * i5
    let i7 ← relation.SHELLS - 1#usize
    let i8 ← i7 + i
    let i9 ← Array.index_usize low i8
    let i10 ← lift (UScalar.hcast .I64 i9)
    let i11 ← h * i10
    let i12 ← i6 + i11
    let lo1 ← lo + i12
    let i13 ← Array.index_usize high i
    let i14 ← lift (UScalar.hcast .I64 i13)
    let i15 ← low_part * i14
    let i16 ← relation.SHELLS - 1#usize
    let i17 ← i16 + i
    let i18 ← Array.index_usize high i17
    let i19 ← lift (UScalar.hcast .I64 i18)
    let i20 ← h * i19
    let i21 ← i15 + i20
    let hi1 ← hi + i21
    ok (cont (iter1, w3, lo1, hi1))

/-- [glaze_proof::relation::put_shell]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_shell_loop
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (w : Slice (alloc.vec.Vec field.Fp)) (low : Array Std.U32 63#usize)
  (high : Array Std.U32 63#usize) (t : Std.Usize) (u : Std.Usize)
  (lo : Std.I64) (hi : Std.I64) :
  Result ((Slice (alloc.vec.Vec field.Fp)) × Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, w1, lo1, hi1) => relation.put_shell_loop.body l low high t u
      iter1 w1 lo1 hi1)
    (iter, w, lo, hi)

/-- [glaze_proof::relation::put_shell]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.put_shell
  (l : relation.Layout) (w : Slice (alloc.vec.Vec field.Fp))
  (low : Array Std.U32 63#usize) (high : Array Std.U32 63#usize)
  (t : Std.Usize) (u : Std.Usize) :
  Result ((Std.I64 × Std.I64) × (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (w1, lo, hi) ←
    relation.put_shell_loop { start := 0#usize, «end» := relation.SHELLS } l w
      low high t u 0#i64 0#i64
  ok ((lo, hi), w1)

/-- [glaze_proof::relation::square_norm]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.square_norm_loop.body
  (a : Array Std.I32 257#usize) (iter : core.ops.range.Range Std.Usize)
  (norm : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done norm)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Array.index_usize a t
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← i1 * i3
    let norm1 ← norm + i4
    ok (cont (iter1, norm1))

/-- [glaze_proof::relation::square_norm]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.square_norm_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 257#usize)
  (norm : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, norm1) => relation.square_norm_loop.body a iter1 norm1)
    (iter, norm)

/-- [glaze_proof::relation::square_norm]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.square_norm (a : Array Std.I32 257#usize) : Result Std.I64 := do
  relation.square_norm_loop { start := 0#usize, «end» := relation.NA } a 0#i64

/-- [glaze_proof::relation::put_fixed]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_fixed_loop0.body
  (entries : Slice field.Fp) (places : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp))) (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let (r, c) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) places i
    let f ← Slice.index_usize entries i
    let (v, index_mut_back) ← Slice.index_mut_usize w r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v c
    let v1 := index_mut_back1 f
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [glaze_proof::relation::put_fixed]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_fixed_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  (entries : Slice field.Fp) (places : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.put_fixed_loop0.body entries places iter1 w1)
    (iter, w)

/-- [glaze_proof::relation::put_fixed]: loop body 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.put_fixed_loop1.body
  (l : relation.Layout) (key : Slice (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp))) (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let v ← Slice.index_usize key i
    let v1 ← alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v
    let i1 ← Array.index_usize l.first relation.KV
    let i2 ← i1 + i
    let (v2, index_mut_back) ← Slice.index_mut_usize w i2
    let w1 := index_mut_back v2
    let s ← Slice.update w1 i2 v1
    ok (cont (iter1, s))

/-- [glaze_proof::relation::put_fixed]: loop 1:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.put_fixed_loop1
  (iter : core.ops.range.Range Std.Usize) (l : relation.Layout)
  (w : Slice (alloc.vec.Vec field.Fp)) (key : Slice (alloc.vec.Vec field.Fp)) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.put_fixed_loop1.body l key iter1 w1)
    (iter, w)

/-- [glaze_proof::relation::put_fixed]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.put_fixed
  (l : relation.Layout) (w : Slice (alloc.vec.Vec field.Fp))
  (entries : Slice field.Fp) (key : Slice (alloc.vec.Vec field.Fp)) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  let places ← relation.Layout.leaf_places l
  let i := alloc.vec.Vec.len places
  let w1 ←
    relation.put_fixed_loop0 { start := 0#usize, «end» := i } w entries places
  let i1 := Slice.len key
  relation.put_fixed_loop1 { start := 0#usize, «end» := i1 } l w1 key

/-- [glaze_proof::relation::isqrt]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.isqrt_loop.body
  (x : Std.I64) (iter : core.ops.range.Range Std.I32) (r : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done r)
  | some i =>
    let i1 ← 30#i32 - i
    let i2 ← 1#i64 <<< i1
    let t ← lift (r ||| i2)
    let i3 ← 30#i32 - i
    let i4 ← 1#i64 <<< i3
    let i5 ← t * t
    let i6 ← x - i5
    let i7 ← field.negative i6
    let i8 ← lift (~~~ i7)
    let i9 ← lift (i4 &&& i8)
    let r1 ← lift (r ||| i9)
    ok (cont (iter1, r1))

/-- [glaze_proof::relation::isqrt]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.isqrt_loop
  (iter : core.ops.range.Range Std.I32) (x : Std.I64) (r : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, r1) => relation.isqrt_loop.body x iter1 r1)
    (iter, r)

/-- [glaze_proof::relation::isqrt]:
    Source: 'glaze/proof/src/relation.rs' -/
@[reducible]
def _root_.glaze_proof.relation.isqrt (x : Std.I64) : Result Std.I64 := do
  relation.isqrt_loop { start := 0#i32, «end» := 31#i32 } x 0#i64

/-- [glaze_proof::relation::slack_split]: loop body 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.relation.slack_split_loop.body
  (x : Std.I64) (iter : core.ops.range.Range Std.I64) (count : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done count)
  | some k =>
    let i ← relation.half relation.SLACK_DIGITS
    let i1 ← relation.SLACK_TOP
    let i2 ← k * i1
    let i3 ← i + i2
    let i4 ← relation.size x
    let i5 ← i3 - i4
    let i6 ← field.negative i5
    let count1 ← count - i6
    ok (cont (iter1, count1))

/-- [glaze_proof::relation::slack_split]: loop 0:
    Source: 'glaze/proof/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_proof.relation.slack_split_loop
  (iter : core.ops.range.Range Std.I64) (x : Std.I64) (count : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, count1) => relation.slack_split_loop.body x iter1 count1)
    (iter, count)

/-- [glaze_proof::relation::slack_split]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.slack_split
  (x : Std.I64) : Result (Option (Std.I64 × Std.I64)) := do
  let i ← relation.size x
  let b ← ct.open core.core.marker.CopyBool (i > relation.SLACK)
  if b
  then ok none
  else
    let count ←
      relation.slack_split_loop { start := 0#i64, «end» := 4#i64 } x 0#i64
    let s ← field.negative x
    let i1 ← lift (count ^^^ s)
    let top ← i1 - s
    let i2 ← relation.SLACK_TOP
    let i3 ← i2 * top
    let i4 ← x - i3
    ok (some (top, i4))

/-- [glaze_proof::relation::witness]:
    Source: 'glaze/proof/src/relation.rs' -/
def _root_.glaze_proof.relation.witness
  (l : relation.Layout) (st : relation.Statement) (pre : relation.Pre)
  (radius : Std.U32) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    field.Fp))) relation.Unfit)
  := do
  let d ← relation.Layout.plan l
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO l.s
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v l.rows
  let w ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v1
  let r ← relation.Pre.entries pre
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) w
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) val
    let s1 := alloc.vec.Vec.deref v3
    let r1 ← relation.key_rows l pre.kappa
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          field.Fp.Insts.ZeroizeDefaultIsZeroes))) val1
      let s2 := alloc.vec.Vec.deref v4
      let s3 ← relation.put_fixed l s s1 s2
      let i ← relation.NORM * relation.NORM
      let i1 ← relation.half 8#usize
      let i2 ← i - i1
      let i3 ← relation.square_norm pre.a
      let i4 ← i2 - i3
      let o ← relation.balanced i4 8#usize
      let r2 ← core.option.Option.ok_or o relation.Unfit.Range
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v5 := deref_mut_back1 s3
        let w1 := deref_mut_back v5
        let (v6, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            field.Fp.Insts.ZeroizeDefaultIsZeroes))) w1
        let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
        let v7 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) val2
        let s5 := alloc.vec.Vec.deref v7
        let s6 ← relation.put_digits l s4 relation.DIGITS d.norm s5
        let i5 ← lift (pre.index ||| pre.index_top)
        let b ← ct.open core.core.marker.CopyBool (i5 >= 32#u8)
        if b
        then ok (core.result.Result.Err relation.Unfit.Index)
        else
          let i6 ← lift (UScalar.cast .Usize pre.index)
          let i7 ← Array.index_usize st.shifts 0#usize
          let i8 ← lift (UScalar.cast .Usize i7)
          let i9 ← i6 + i8
          let t ← lift (i9 &&& 31#usize)
          let i10 ← lift (UScalar.cast .Usize pre.index_top)
          let i11 ← Array.index_usize st.shifts 1#usize
          let i12 ← lift (UScalar.cast .Usize i11)
          let i13 ← i10 + i12
          let u ← lift (i13 &&& 31#usize)
          let v8 := deref_mut_back3 s6
          let w2 := deref_mut_back2 v8
          let (v9, deref_mut_back4) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              field.Fp.Insts.ZeroizeDefaultIsZeroes))) w2
          let (s7, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v9)
          let ((lo, hi), s8) ← relation.put_shell l s7 st.low st.high t u
          let rho ← lift (UScalar.hcast .I64 radius)
          let i14 ← rho - lo
          let i15 ← relation.half 4#usize
          let i16 ← i14 - i15
          let o1 ← relation.balanced i16 4#usize
          let r3 ← core.option.Option.ok_or o1 relation.Unfit.Shell
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let i17 ← hi - rho
            let i18 ← relation.half 4#usize
            let i19 ← i17 - i18
            let o2 ← relation.balanced i19 4#usize
            let r4 ← core.option.Option.ok_or o2 relation.Unfit.Shell
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let v10 := deref_mut_back5 s8
              let w3 := deref_mut_back4 v10
              let (v11, deref_mut_back6) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  field.Fp.Insts.ZeroizeDefaultIsZeroes))) w3
              let (s9, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v11)
              let v12 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  I64.Insts.ZeroizeDefaultIsZeroes)) val3
              let s10 := alloc.vec.Vec.deref v12
              let s11 ← relation.put_digits l s9 relation.DIGITS d.low s10
              let v13 := deref_mut_back7 s11
              let w4 := deref_mut_back6 v13
              let (v14, deref_mut_back8) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  field.Fp.Insts.ZeroizeDefaultIsZeroes))) w4
              let (s12, deref_mut_back9) ← lift (alloc.vec.Vec.deref_mut v14)
              let v15 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  I64.Insts.ZeroizeDefaultIsZeroes)) val4
              let s13 := alloc.vec.Vec.deref v15
              let s14 ← relation.put_digits l s12 relation.DIGITS d.high s13
              let v16 := deref_mut_back9 s14
              let w5 := deref_mut_back8 v16
              let (v17, deref_mut_back10) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  field.Fp.Insts.ZeroizeDefaultIsZeroes))) w5
              let (s15, deref_mut_back11) ← lift (alloc.vec.Vec.deref_mut v17)
              let i20 ← lift (UScalar.cast .U64 radius)
              let f ← field.Fp.new i20
              let s16 ← relation.set l s15 relation.KB 257#usize f
              let v18 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 257#usize
              let k ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
                  v18
              let v19 := deref_mut_back11 s16
              let w6 := deref_mut_back10 v19
              let (v20, deref_mut_back12) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  field.Fp.Insts.ZeroizeDefaultIsZeroes))) w6
              let (s17, deref_mut_back13) ← lift (alloc.vec.Vec.deref_mut v20)
              let (v21, deref_mut_back14) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  I64.Insts.ZeroizeDefaultIsZeroes)) k
              let (s18, deref_mut_back15) ← lift (alloc.vec.Vec.deref_mut v21)
              let (kk, s19, s20) ←
                relation.put_product l s17 s18 st.challenge pre.kappa
              let i21 ← lift (UScalar.hcast .I128 st.b_scaled)
              let i22 ← lift (UScalar.hcast .I128 st.b_scaled)
              let b2 ← i21 * i22
              let i23 ← 1#u64 <<< 16#i32
              if st.b_scaled >= i23
              then ok (core.result.Result.Err relation.Unfit.Pad)
              else
                let b1 ← ct.open core.core.marker.CopyBool (b2 < kk)
                if b1
                then ok (core.result.Result.Err relation.Unfit.Pad)
                else
                  let i24 ← b2 - kk
                  let x ← lift (IScalar.cast .I64 i24)
                  let sigma ← relation.isqrt x
                  let i25 ← sigma * sigma
                  let rest ← x - i25
                  let v22 := deref_mut_back15 s20
                  let k1 := deref_mut_back14 v22
                  let (v23, deref_mut_back16) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      I64.Insts.ZeroizeDefaultIsZeroes)) k1
                  let (_, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice Std.I64) v23
                      256#usize
                  let v24 := deref_mut_back13 s19
                  let w7 := deref_mut_back12 v24
                  let (v25, deref_mut_back17) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      field.Fp.Insts.ZeroizeDefaultIsZeroes))) w7
                  let (s21, deref_mut_back18) ←
                    lift (alloc.vec.Vec.deref_mut v25)
                  let f1 ← field.Fp.from_i64 sigma
                  let s22 ← relation.set l s21 relation.KB 256#usize f1
                  let v26 := deref_mut_back18 s22
                  let w8 := deref_mut_back17 v26
                  let (v27, deref_mut_back19) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      field.Fp.Insts.ZeroizeDefaultIsZeroes))) w8
                  let (s23, deref_mut_back20) ←
                    lift (alloc.vec.Vec.deref_mut v27)
                  let i26 ← relation.half 6#usize
                  let i27 ← sigma - i26
                  let o3 ← relation.balanced i27 6#usize
                  let r5 ← core.option.Option.ok_or o3 relation.Unfit.Pad
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let v28 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        I64.Insts.ZeroizeDefaultIsZeroes)) val5
                    let s24 := alloc.vec.Vec.deref v28
                    let s25 ←
                      relation.put_digits l s23 relation.DIGITS d.sigma s24
                    let v29 := deref_mut_back20 s25
                    let w9 := deref_mut_back19 v29
                    let (v30, deref_mut_back21) ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        field.Fp.Insts.ZeroizeDefaultIsZeroes))) w9
                    let (s26, deref_mut_back22) ←
                      lift (alloc.vec.Vec.deref_mut v30)
                    let i28 ← relation.half 6#usize
                    let i29 ← rest - i28
                    let o4 ← relation.balanced i29 6#usize
                    let r6 ← core.option.Option.ok_or o4 relation.Unfit.Pad
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      let v31 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          I64.Insts.ZeroizeDefaultIsZeroes)) val6
                      let s27 := alloc.vec.Vec.deref v31
                      let s28 ←
                        relation.put_digits l s26 relation.DIGITS d.pad_low s27
                      let v32 := deref_mut_back22 s28
                      let w10 := deref_mut_back21 v32
                      let (v33, deref_mut_back23) ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          field.Fp.Insts.ZeroizeDefaultIsZeroes))) w10
                      let (s29, deref_mut_back24) ←
                        lift (alloc.vec.Vec.deref_mut v33)
                      let i30 ← 2#i64 * sigma
                      let i31 ← i30 - rest
                      let i32 ← relation.half 6#usize
                      let i33 ← i31 - i32
                      let o5 ← relation.balanced i33 6#usize
                      let r7 ← core.option.Option.ok_or o5 relation.Unfit.Pad
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue val7 =>
                        let v34 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) val7
                        let s30 := alloc.vec.Vec.deref v34
                        let s31 ←
                          relation.put_digits l s29 relation.DIGITS d.pad_high
                            s30
                        let v35 := deref_mut_back24 s31
                        let w11 := deref_mut_back23 v35
                        let (v36, deref_mut_back25) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            field.Fp.Insts.ZeroizeDefaultIsZeroes))) w11
                        let (s32, deref_mut_back26) ←
                          lift (alloc.vec.Vec.deref_mut v36)
                        let v37 := index_mut_back sigma
                        let k2 := deref_mut_back16 v37
                        let v38 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            I64.Insts.ZeroizeDefaultIsZeroes)) k2
                        let s33 := alloc.vec.Vec.deref v38
                        let (ip, s34) ←
                          relation.put_rotated l s32 st.rotation pre.a s33
                        let i34 ← 531441#i64 / 2#i64
                        let i35 ← ip + i34
                        let i36 ← 531441#i64 <<< 38#i32
                        let i37 ← i35 + i36
                        let i38 ← lift (IScalar.hcast .U64 i37)
                        let i39 ← lift (IScalar.hcast .U64 531441#i64)
                        let i40 ← field.quotient i38 i39
                        let i41 ← lift (UScalar.hcast .I64 i40)
                        let i42 ← 1#i64 <<< 38#i32
                        let n1 ← i41 - i42
                        let i43 ← n1 * 531441#i64
                        let n0 ← ip - i43
                        let v39 := deref_mut_back26 s34
                        let w12 := deref_mut_back25 v39
                        let (v40, deref_mut_back27) ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            field.Fp.Insts.ZeroizeDefaultIsZeroes))) w12
                        let (s35, deref_mut_back28) ←
                          lift (alloc.vec.Vec.deref_mut v40)
                        let o6 ← relation.balanced n1 8#usize
                        let r8 ← core.option.Option.ok_or o6 relation.Unfit.Cut
                        let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                        match cf8 with
                        | core.ops.control_flow.ControlFlow.Continue val8 =>
                          let v41 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              I64.Insts.ZeroizeDefaultIsZeroes)) val8
                          let s36 := alloc.vec.Vec.deref v41
                          let s37 ←
                            relation.put_digits l s35 relation.DIGITS d.n1 s36
                          let v42 := deref_mut_back28 s37
                          let w13 := deref_mut_back27 v42
                          let (v43, deref_mut_back29) ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              field.Fp.Insts.ZeroizeDefaultIsZeroes))) w13
                          let (s38, deref_mut_back30) ←
                            lift (alloc.vec.Vec.deref_mut v43)
                          let o7 ← relation.balanced n0 6#usize
                          let r9 ←
                            core.option.Option.ok_or o7 relation.Unfit.Cut
                          let cf9 ←
                            core.result.Result.Insts.CoreOpsTry.branch r9
                          match cf9 with
                          | core.ops.control_flow.ControlFlow.Continue val9 =>
                            let v44 ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                I64.Insts.ZeroizeDefaultIsZeroes)) val9
                            let s39 := alloc.vec.Vec.deref v44
                            let s40 ←
                              relation.put_digits l s38 relation.DIGITS 
                                d.n0 s39
                            let v45 := deref_mut_back30 s40
                            let w14 := deref_mut_back29 v45
                            let (v46, deref_mut_back31) ←
                              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (alloc.vec.Vec.Insts.ZeroizeZeroize
                                (zeroize.Zeroize.Blanket
                                field.Fp.Insts.ZeroizeDefaultIsZeroes))) w14
                            let (s41, deref_mut_back32) ←
                              lift (alloc.vec.Vec.deref_mut v46)
                            let f2 ← field.Fp.from_i64 n1
                            let s42 ←
                              relation.set l s41 relation.FB 257#usize f2
                            let i44 ← lift (UScalar.hcast .I64 st.multiplier)
                            let f3 ← field.Fp.from_i64 i44
                            let i45 ← lift (UScalar.cast .U64 radius)
                            let f4 ← field.Fp.new i45
                            let f5 ←
                              field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
                            let f6 ← field.Fp.from_i64 n1
                            let prod ←
                              field.Fp.Insts.CoreOpsArithMulFpFp.mul f5 f6
                            let f7 ←
                              field.Fp.Insts.CoreOpsArithSubFpFp.sub 
                                st.sent pre.e
                            let f8 ←
                              field.Fp.Insts.CoreOpsArithAddFpFp.add f7
                                st.half_b2
                            let f9 ←
                              field.Fp.Insts.CoreOpsArithAddFpFp.add f8 prod
                            let slack ← field.Fp.centered f9
                            let o8 ← relation.slack_split slack
                            let r10 ←
                              core.option.Option.ok_or o8 relation.Unfit.Slack
                            let cf10 ←
                              core.result.Result.Insts.CoreOpsTry.branch r10
                            match cf10 with
                            | core.ops.control_flow.ControlFlow.Continue val10
                              =>
                              let (top, rest1) := val10
                              let v47 := deref_mut_back32 s42
                              let w15 := deref_mut_back31 v47
                              let (v48, deref_mut_back33) ←
                                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                                  (zeroize.Zeroize.Blanket
                                  field.Fp.Insts.ZeroizeDefaultIsZeroes))) w15
                              let (s43, deref_mut_back34) ←
                                lift (alloc.vec.Vec.deref_mut v48)
                              let o9 ←
                                relation.balanced rest1 relation.SLACK_DIGITS
                              let r11 ←
                                core.option.Option.ok_or o9
                                  relation.Unfit.Slack
                              let cf11 ←
                                core.result.Result.Insts.CoreOpsTry.branch r11
                              match cf11 with
                              | core.ops.control_flow.ControlFlow.Continue
                                val11 =>
                                let v49 ←
                                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                                    (zeroize.Zeroize.Blanket
                                    I64.Insts.ZeroizeDefaultIsZeroes)) val11
                                let s44 := alloc.vec.Vec.deref v49
                                let s45 ←
                                  relation.put_digits l s43 relation.DIGITS
                                    d.slack s44
                                let v50 := deref_mut_back34 s45
                                let w16 := deref_mut_back33 v50
                                let (v51, deref_mut_back35) ←
                                  zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                                    (zeroize.Zeroize.Blanket
                                    field.Fp.Insts.ZeroizeDefaultIsZeroes)))
                                    w16
                                let (s46, deref_mut_back36) ←
                                  lift (alloc.vec.Vec.deref_mut v51)
                                let i46 ← d.slack + relation.SLACK_DIGITS
                                let f10 ← field.Fp.from_i64 top
                                let s47 ←
                                  relation.set l s46 relation.DIGITS i46 f10
                                let v52 := deref_mut_back36 s47
                                let w17 := deref_mut_back35 v52
                                ok (core.result.Result.Ok w17)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  (zeroize.Zeroizing (alloc.vec.Vec
                                  (alloc.vec.Vec field.Fp)))
                                  (core.convert.FromSame relation.Unfit)
                                  residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                (zeroize.Zeroizing (alloc.vec.Vec
                                (alloc.vec.Vec field.Fp)))
                                (core.convert.FromSame relation.Unfit) residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
                              field.Fp))) (core.convert.FromSame
                              relation.Unfit) residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
                            field.Fp))) (core.convert.FromSame relation.Unfit)
                            residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
                          field.Fp))) (core.convert.FromSame relation.Unfit)
                          residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
                        field.Fp))) (core.convert.FromSame relation.Unfit)
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
                      field.Fp))) (core.convert.FromSame relation.Unfit)
                      residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
                (core.convert.FromSame relation.Unfit) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
              (core.convert.FromSame relation.Unfit) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
          (core.convert.FromSame relation.Unfit) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
        (core.convert.FromSame relation.Unfit) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
      (core.convert.FromSame relation.Unfit) residual

end glaze_proof
