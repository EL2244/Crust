-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Field
import Rust.Pingo.Funs.Hash
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Seeds
import Rust.Pingo.Funs.Squares
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::relation::rule::NORM]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.NORM : Std.Usize := 0#usize

/-- [pingo::relation::rule::RANK]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.RANK : Std.Usize := 1#usize

/-- [pingo::relation::rule::RADIUS]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.RADIUS : Std.Usize := 2#usize

/-- [pingo::relation::rule::PAD_LONG]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.PAD_LONG : Std.Usize := 3#usize

/-- [pingo::relation::rule::PAD_SHORT]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.PAD_SHORT : Std.Usize := 4#usize

/-- [pingo::relation::rule::PRODUCT]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.PRODUCT : Std.Usize := 5#usize

/-- [pingo::relation::rule::GAP]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.GAP : Std.Usize := 6#usize

/-- [pingo::relation::rule::BOUND]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.BOUND : Std.Usize := 7#usize

/-- [pingo::relation::rule::SHELL]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.SHELL : Std.Usize := 8#usize

/-- [pingo::relation::rule::BIT]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.rule.BIT : Std.Usize := 24#usize

/-- [pingo::relation::EQUATIONS]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.EQUATIONS : Std.Usize := 37#usize

/-- [pingo::relation::LEVELS]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.LEVELS : Std.Usize := 9#usize

/-- [pingo::relation::PLACES]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.PLACES : Std.Usize := 437#usize

/-- [pingo::relation::WIDTH]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.WIDTH : Result Std.Usize := 1#usize <<< relation.LEVELS

/-- [pingo::relation::NORM]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.NORM : Result Std.I64 := do
  let i ← 1#i64 <<< params.DIRECTION_BITS
  i + 8#i64

/-- [pingo::relation::LABEL]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.LABEL : Str := Rust.toStr "pingo/fold"

/-- [pingo::relation::{impl core::clone::Clone for pingo::relation::Statement<'a>}::clone]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.Statement.Insts.CoreCloneClone.clone
  (self : relation.Statement) : Result relation.Statement := do
  ok self

/-- Trait implementation: [pingo::relation::{impl core::clone::Clone for pingo::relation::Statement<'a>}]
    Source: 'glaze/shared/src/relation.rs' -/
@[reducible]
def _root_.pingo.relation.Statement.Insts.CoreCloneClone : core.clone.Clone
  relation.Statement := {
  clone := relation.Statement.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::relation::{impl core::marker::Copy for pingo::relation::Statement<'a>}]
    Source: 'glaze/shared/src/relation.rs' -/
@[reducible]
def _root_.pingo.relation.Statement.Insts.CoreMarkerCopy : core.marker.Copy
  relation.Statement := {
  cloneInst := relation.Statement.Insts.CoreCloneClone
}

/-- [pingo::relation::{impl core::clone::Clone for pingo::relation::Witness<'a>}::clone]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.Witness.Insts.CoreCloneClone.clone
  (self : relation.Witness) : Result relation.Witness := do
  ok self

/-- Trait implementation: [pingo::relation::{impl core::clone::Clone for pingo::relation::Witness<'a>}]
    Source: 'glaze/shared/src/relation.rs' -/
@[reducible]
def _root_.pingo.relation.Witness.Insts.CoreCloneClone : core.clone.Clone relation.Witness
  := {
  clone := relation.Witness.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::relation::{impl core::marker::Copy for pingo::relation::Witness<'a>}]
    Source: 'glaze/shared/src/relation.rs' -/
@[reducible]
def _root_.pingo.relation.Witness.Insts.CoreMarkerCopy : core.marker.Copy relation.Witness
  := {
  cloneInst := relation.Witness.Insts.CoreCloneClone
}

/-- [pingo::relation::whole]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.whole_loop.body
  (kappa : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize kappa t
    let out1 ← Array.update out t i
    let i1 ← Array.index_usize kappa t
    let i2 ← 256#usize - t
    let i3 ← -. i1
    let a ← Array.update out1 i2 i3
    ok (cont (iter1, a))

/-- [pingo::relation::whole]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.whole_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 128#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => relation.whole_loop.body kappa iter1 out1)
    (iter, out)

/-- [pingo::relation::whole]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.whole
  (kappa : Array Std.I64 128#usize) : Result (Array Std.I64 256#usize) := do
  let out := Array.repeat 256#usize 0#i64
  let i ← Array.index_usize kappa 0#usize
  let a ← Array.update out 0#usize i
  relation.whole_loop { start := 1#usize, «end» := params.KAPPA } kappa a

/-- [pingo::relation::within]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.within
  (x : Std.I128) (bits : Std.U32) (bad : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  let i ← lift (IScalar.hcast .U128 x)
  let past ← i >>> bits
  let bad1 ← lift (bad ||| past)
  let i1 ← lift (UScalar.cast .U64 past)
  let i2 ← past >>> 64#i32
  let i3 ← lift (UScalar.cast .U64 i2)
  let some1 ← lift (i1 ||| i3)
  let i4 ← core.num.U64.wrapping_neg some1
  let i5 ← lift (some1 ||| i4)
  let i6 ← i5 >>> 63#i32
  let i7 ← lift (core.num.U64.wrapping_sub i6 1#u64)
  let keep ← core.hint.black_box i7
  let i8 ← lift (UScalar.hcast .I64 keep)
  let i9 ← lift (IScalar.cast .I128 i8)
  let i10 ← lift (x &&& i9)
  let i11 ← lift (IScalar.hcast .U128 i10)
  ok (i11, bad1)

/-- [pingo::relation::put]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.put_loop.body
  («at» : Std.Usize) (y : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I128)
  (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128) ×
    Std.I128) ((Slice Std.I128) × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sum))
  | some i =>
    let i1 ← Slice.index_usize y i
    let i2 ← «at» + i
    let s ← Slice.update out i2 i1
    let i3 ← Slice.index_usize y i
    let i4 ← Slice.index_usize y i
    let i5 ← lift (core.num.I128.wrapping_mul i3 i4)
    let sum1 ← sum + i5
    ok (cont (iter1, s, sum1))

/-- [pingo::relation::put]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.put_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I128)
  («at» : Std.Usize) (y : Slice Std.I128) (sum : Std.I128) :
  Result ((Slice Std.I128) × Std.I128)
  := do
  loop
    (fun (iter1, out1, sum1) => relation.put_loop.body «at» y iter1 out1 sum1)
    (iter, out, sum)

/-- [pingo::relation::put]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.put
  (out : Slice Std.I128) («at» : Std.Usize) (y : Slice Std.I128) (n : Std.U128)
  (bad : Std.U128) :
  Result ((Slice Std.I128) × Std.U128)
  := do
  let i := Slice.len y
  let (out1, sum) ←
    relation.put_loop { start := 0#usize, «end» := i } out «at» y 0#i128
  let i1 ← lift (IScalar.hcast .U128 sum)
  let i2 ← lift (i1 ^^^ n)
  let bad1 ← lift (bad ||| i2)
  ok (out1, bad1)

/-- [pingo::relation::entries]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.entries_loop0.body
  (kc : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (long : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i =>
    let i1 ← Array.index_usize kc i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← Array.index_usize kc i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let long1 ← long + i5
    ok (cont (iter1, long1))

/-- [pingo::relation::entries]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.entries_loop0
  (iter : core.ops.range.Range Std.Usize) (kc : Array Std.I64 256#usize)
  (long : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, long1) => relation.entries_loop0.body kc iter1 long1)
    (iter, long)

/-- [pingo::relation::entries]: loop body 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.entries_loop1_loop0.body
  (a : Array Std.I64 257#usize) (row : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (turned : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some j =>
    let i ← Slice.index_usize row j
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Array.index_usize a j
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let turned1 ← lift (core.num.I64.wrapping_add turned i3)
    ok (cont (iter1, turned1))

/-- [pingo::relation::entries]: loop 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.entries_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 257#usize)
  (row : Slice Std.I32) (turned : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, turned1) => relation.entries_loop1_loop0.body a row iter1
      turned1)
    (iter, turned)

/-- [pingo::relation::entries]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.entries_loop1.body
  (s : Slice Std.I32) (a : Array Std.I64 257#usize)
  (kc : Array Std.I64 256#usize) (pad : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128)
  (norm : Std.I64) (product : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × Std.I64 × Std.I128) ((alloc.vec.Vec Std.I128) × Std.I64 ×
    Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, norm, product))
  | some i =>
    let i1 ← i * params.DIM
    let i2 ← i + 1#usize
    let i3 ← i2 * params.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I32) s { start := i1, «end» := i3 }
    let turned ←
      relation.entries_loop1_loop0 { start := 0#usize, «end» := params.DIM } a
        row 0#i64
    let i4 ← lift (IScalar.cast .I128 turned)
    let i5 ←
      if i < 256#usize
      then Array.index_usize kc i
      else ok (IScalar.cast .I64 pad)
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← i4 * i6
    let product1 ← product + i7
    let i8 ← Array.index_usize a i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        out i
    let i9 ← lift (IScalar.cast .I128 i8)
    let i10 ← Array.index_usize a i
    let i11 ← Array.index_usize a i
    let i12 ← lift (core.num.I64.wrapping_mul i10 i11)
    let norm1 ← lift (core.num.I64.wrapping_add norm i12)
    let out1 := index_mut_back i9
    ok (cont (iter1, out1, norm1, product1))

/-- [pingo::relation::entries]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.entries_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.I32)
  (a : Array Std.I64 257#usize) (out : alloc.vec.Vec Std.I128)
  (kc : Array Std.I64 256#usize) (norm : Std.I64) (pad : Std.I128)
  (product : Std.I128) :
  Result ((alloc.vec.Vec Std.I128) × Std.I64 × Std.I128)
  := do
  loop
    (fun (iter1, out1, norm1, product1) => relation.entries_loop1.body s a kc
      pad iter1 out1 norm1 product1)
    (iter, out, norm, product)

/-- [pingo::relation::entries]: loop body 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.entries_loop2.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I128) (bound : Std.I64) («end» : Std.I64)
  (named : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × Std.I64 × Std.I64 × Std.I64) ((alloc.vec.Vec Std.I128) ×
    Std.I64 × Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bound, «end», named))
  | some l =>
    let i1 ← lift (i ^^^ l)
    let other ← lift (UScalar.hcast .I64 i1)
    let i2 ← core.num.I64.wrapping_neg other
    let i3 ← lift (other ||| i2)
    let i4 ← i3 >>> 63#i32
    let i5 ← lift (~~~ i4)
    let here ← core.hint.black_box i5
    let a ← params.TAILS
    let i6 ← Array.index_usize a l
    let i7 ← lift (UScalar.hcast .I64 i6)
    let i8 ← i7 - 1#i64
    let i9 ← lift (here &&& i8)
    let bound1 ← lift (bound ||| i9)
    let i10 ← Array.index_usize params.ENDS l
    let i11 ← lift (here &&& i10)
    let end1 ← lift («end» ||| i11)
    let named1 ← lift (named ||| here)
    if l > 0#usize
    then
      let i12 ← lift (here &&& 1#i64)
      let i13 ← params.at.SHELL + l
      let i14 ← i13 - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.I128) out i14
      let i15 ← lift (IScalar.cast .I128 i12)
      let out1 := index_mut_back i15
      ok (cont (iter1, out1, bound1, end1, named1))
    else ok (cont (iter1, out, bound1, end1, named1))

/-- [pingo::relation::entries]: loop 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.entries_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.I128) (bound : Std.I64) («end» : Std.I64)
  (named : Std.I64) :
  Result ((alloc.vec.Vec Std.I128) × Std.I64 × Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, out1, bound1, end1, named1) => relation.entries_loop2.body i
      iter1 out1 bound1 end1 named1)
    (iter, out, bound, «end», named)

/-- [pingo::relation::entries]: loop body 4:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.entries_loop3.body
  (a : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize a l
    let i1 ← i >>> 1#i32
    let i2 ← params.at.HALVES + l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        out i2
    let i3 ← lift (UScalar.hcast .I128 i1)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [pingo::relation::entries]: loop 4:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.entries_loop3
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 13#usize)
  (out : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => relation.entries_loop3.body a iter1 out1)
    (iter, out)

/-- [pingo::relation::entries]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.entries
  (d : params.Derived) (st : relation.Statement) (w : relation.Witness) :
  Result ((alloc.vec.Vec Std.I128) × Bool)
  := do
  let i ← params.ENTRIES
  let out ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i
  let full ← relation.whole w.kappa
  let kc ← glaze.ring.mul_sparse st.c full
  let long ←
    relation.entries_loop0 { start := 0#usize, «end» := 256#usize } kc 0#i128
  let i1 ← lift (IScalar.cast .I128 d.b)
  let i2 ← lift (IScalar.cast .I128 d.b)
  let i3 ← i1 * i2
  let i4 ← i3 - long
  let (i5, bad) ← relation.within i4 62#u32 0#u128
  let room ← lift (UScalar.hcast .I128 i5)
  let i6 ← lift (IScalar.hcast .U128 room)
  let i7 ← glaze.fixed.isqrt i6
  let pad ← lift (UScalar.hcast .I128 i7)
  let (out1, norm, product) ←
    relation.entries_loop1 { start := 0#usize, «end» := params.DIM }
      st.rotation w.a out kc 0#i64 pad 0#i128
  let (out2, bound, «end», named) ←
    relation.entries_loop2 { start := 0#usize, «end» := params.SHELLS } 
      w.shell out1 0#i64 0#i64 0#i64
  let i8 ← lift (~~~ named)
  let i9 ← lift (IScalar.hcast .U128 i8)
  let bad1 ← lift (bad ||| i9)
  let sum ← w.u + st.shift
  let i10 ← 1#u64 <<< params.RANK_BITS
  let i11 ← i10 - 1#u64
  let i12 ← lift (sum &&& i11)
  let rank ← lift (UScalar.hcast .I128 i12)
  let i13 ← lift (IScalar.cast .I128 w.score)
  let i14 ← i13 <<< 63#i32
  let i15 ← i14 + d.half
  let i16 ← lift (IScalar.cast .I128 w.radius)
  let i17 ← lift (core.num.I128.wrapping_mul product i16)
  let gap ← i15 + i17
  let i18 ← lift (UScalar.hcast .I64 st.sent)
  let i19 ← seeds.mask_of w.sums
  let i20 ← lift (UScalar.hcast .I64 i19)
  let i21 ← i18 + i20
  let carry ← i21 - w.score
  let i22 ← 1#i64 <<< params.SCORE_BITS
  let i23 ← i22 - 1#i64
  let i24 ← lift (carry &&& i23)
  let i25 ← lift (IScalar.hcast .U128 i24)
  let bad2 ← lift (bad1 ||| i25)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out2 params.at.U
  let i26 ← lift (UScalar.hcast .I128 w.u)
  let i27 ← sum >>> params.RANK_BITS
  let out3 := index_mut_back i26
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out3 params.at.WRAP
  let i28 ← lift (UScalar.hcast .I128 i27)
  let out4 := index_mut_back1 i28
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out4 params.at.RADIUS
  let i29 ← lift (IScalar.cast .I128 w.radius)
  let out5 := index_mut_back2 i29
  let (_, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out5 params.at.PAD
  let out6 := index_mut_back3 pad
  let (_, index_mut_back4) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out6 params.at.PRODUCT
  let out7 := index_mut_back4 product
  let (_, index_mut_back5) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out7 params.at.GAP
  let out8 := index_mut_back5 gap
  let out9 ←
    relation.entries_loop3 { start := 0#usize, «end» := params.SCORE_BITS }
      w.sums out8
  let i30 ← carry >>> params.SCORE_BITS
  let (_, index_mut_back6) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      out9 params.at.CARRY
  let i31 ← lift (IScalar.cast .I128 i30)
  let i32 ← relation.NORM
  let i33 ← relation.NORM
  let i34 ← i32 * i33
  let i35 ← lift (core.num.I64.wrapping_sub i34 norm)
  let i36 ← lift (IScalar.cast .I128 i35)
  let (i37, bad3) ← relation.within i36 18#u32 bad2
  let i38 ← i37 <<< 2#i32
  let n ← lift (i38 ||| 1#u128)
  let out10 := index_mut_back6 i31
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out10)
  let i39 ← lift (UScalar.cast .U64 n)
  let a ← squares.three i39 squares.NORM
  let s1 ← lift (Array.to_slice a)
  let (s2, bad4) ← relation.put s params.at.SQUARES s1 n bad3
  let i40 ← lift (IScalar.cast .I128 bound)
  let i41 ← lift (core.num.I128.wrapping_sub i40 rank)
  let i42 ← lift (core.num.I128.wrapping_mul rank i41)
  let (i43, bad5) ← relation.within i42 62#u32 bad4
  let i44 ← i43 <<< 2#i32
  let n1 ← lift (i44 ||| 1#u128)
  let out11 := deref_mut_back s2
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out11)
  let i45 ← params.at.SQUARES + 3#usize
  let i46 ← lift (UScalar.cast .U64 n1)
  let a1 ← squares.four i46
  let s4 ← lift (Array.to_slice a1)
  let (s5, bad6) ← relation.put s3 i45 s4 n1 bad5
  let i47 ← lift (core.num.I64.wrapping_sub «end» w.radius)
  let i48 ← lift (core.num.I64.wrapping_mul w.radius i47)
  let i49 ← lift (IScalar.cast .I128 i48)
  let (i50, bad7) ← relation.within i49 32#u32 bad6
  let i51 ← i50 <<< 2#i32
  let n2 ← lift (i51 ||| 1#u128)
  let out12 := deref_mut_back1 s5
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out12)
  let i52 ← params.at.SQUARES + 7#usize
  let i53 ← lift (UScalar.cast .U64 n2)
  let a2 ← squares.three i53 squares.RADIUS
  let s7 ← lift (Array.to_slice a2)
  let (s8, bad8) ← relation.put s6 i52 s7 n2 bad7
  let i54 ← lift (core.num.I128.wrapping_mul pad pad)
  let left ← room - i54
  let (i55, bad9) ← relation.within left 22#u32 bad8
  let i56 ← i55 <<< 2#i32
  let n3 ← lift (i56 ||| 1#u128)
  let out13 := deref_mut_back2 s8
  let (s9, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut out13)
  let i57 ← params.at.SQUARES + 10#usize
  let i58 ← lift (UScalar.cast .U64 n3)
  let a3 ← squares.three i58 squares.PAD
  let s10 ← lift (Array.to_slice a3)
  let (s11, bad10) ← relation.put s9 i57 s10 n3 bad9
  let i59 ← pad + pad
  let i60 ← i59 - left
  let (i61, bad11) ← relation.within i60 22#u32 bad10
  let i62 ← i61 <<< 2#i32
  let n4 ← lift (i62 ||| 1#u128)
  let out14 := deref_mut_back3 s11
  let (s12, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut out14)
  let i63 ← params.at.SQUARES + 13#usize
  let i64 ← lift (UScalar.cast .U64 n4)
  let a4 ← squares.three i64 squares.PAD
  let s13 ← lift (Array.to_slice a4)
  let (s14, bad12) ← relation.put s12 i63 s13 n4 bad11
  let i65 ← d.tolerance - gap
  let (below, bad13) ← relation.within i65 66#u32 bad12
  let i66 ← d.tolerance + gap
  let (above, bad14) ← relation.within i66 66#u32 bad13
  let out15 := deref_mut_back4 s14
  let i67 ← params.at.SQUARES + 16#usize
  let (s15, index_mut_back7) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.I128) out15 { start := i67 }
  let a5 ← squares.rest below above
  let s16 ← lift (Array.to_slice a5)
  let s17 ← core.slice.Slice.copy_from_slice core.marker.CopyI128 s15 s16
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) full
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) kc
  let out16 := index_mut_back7 s17
  let b ← ct.open core.core.marker.CopyBool (bad14 = 0#u128)
  ok (out16, b)

/-- [pingo::relation::spin]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.spin_loop0_loop0.body
  (x : Slice field.Fe) (c : Array Std.I64 256#usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i + 256#usize
    let i2 ← i1 - e
    let i3 ← i2 % 256#usize
    let term ← Slice.index_usize x i3
    let i4 ← Array.index_usize c e
    let f ←
      if (i4 > 0#i64) = (i >= e)
      then
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            out i
        field.Fe.Insts.CoreOpsArithAddFeFe.add f1 term
      else
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
            out i
        field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 term
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        out i
    let out1 := index_mut_back f
    ok (cont (iter1, out1))

/-- [pingo::relation::spin]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.spin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fe)
  (c : Array Std.I64 256#usize) (out : alloc.vec.Vec field.Fe) (e : Std.Usize)
  :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, out1) => relation.spin_loop0_loop0.body x c e iter1 out1)
    (iter, out)

/-- [pingo::relation::spin]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.spin_loop0.body
  (x : Slice field.Fe) (c : Array Std.I64 256#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let i ← Array.index_usize c e
    if i != 0#i64
    then
      let out1 ←
        relation.spin_loop0_loop0 { start := 0#usize, «end» := count } x c out
          e
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::relation::spin]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.spin_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fe)
  (c : Array Std.I64 256#usize) (count : Std.Usize)
  (out : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, out1) => relation.spin_loop0.body x c count iter1 out1)
    (iter, out)

/-- [pingo::relation::spin]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.spin
  (x : Slice field.Fe) (c : Array Std.I64 256#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec field.Fe)
  := do
  let i ← count + 1#usize
  let out := alloc.vec.Vec.with_capacity field.Fe i
  let out1 ←
    alloc.vec.Vec.resize field.Fe.Insts.CoreCloneClone out count field.Fe.ZERO
  relation.spin_loop0 { start := 0#usize, «end» := 256#usize } x c count out1

/-- [pingo::relation::LIMB]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.LIMB : Std.Usize := 29#usize

/-- [pingo::relation::LIMBS]
    Source: 'glaze/shared/src/relation.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.LIMBS : Std.Usize := 9#usize

/-- [pingo::relation::turn]: loop body 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.turn_loop0_loop0_loop0.body
  (row : Slice Std.I32) (l : Std.Usize) (limb : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    257#usize) 9#usize)) (Array (Array Std.I64 257#usize) 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some p =>
    let a ← Array.index_usize sums l
    let i ← Array.index_usize a p
    let i1 ← Slice.index_usize row p
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_mul limb i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let (a1, index_mut_back) ← Array.index_mut_usize sums l
    let a2 ← Array.update a1 p i4
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [pingo::relation::turn]: loop 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.turn_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize) (row : Slice Std.I32)
  (l : Std.Usize) (limb : Std.I64) :
  Result (Array (Array Std.I64 257#usize) 9#usize)
  := do
  loop
    (fun (iter1, sums1) => relation.turn_loop0_loop0_loop0.body row l limb
      iter1 sums1)
    (iter, sums)

/-- [pingo::relation::turn]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.turn_loop0_loop0.body
  (w : Array Std.U64 4#usize) (row : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    257#usize) 9#usize)) (Array (Array Std.I64 257#usize) 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let i ← relation.LIMB * l
    let word ← i / 64#usize
    let i1 ← relation.LIMB * l
    let «from» ← i1 % 64#usize
    let i2 ← Array.index_usize w word
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ←
      if word < 3#usize
      then
        do
        let i5 ← word + 1#usize
        let i6 ← Array.index_usize w i5
        let i7 ← lift (UScalar.cast .U128 i6)
        i7 <<< 64#i32
      else ok 0#u128
    let pair ← lift (i3 ||| i4)
    let i5 ← pair >>> «from»
    let i6 ← lift (UScalar.hcast .I32 i5)
    let i7 ← 1#i32 <<< relation.LIMB
    let i8 ← i7 - 1#i32
    let i9 ← lift (i6 &&& i8)
    let limb ← lift (IScalar.cast .I64 i9)
    let sums1 ←
      relation.turn_loop0_loop0_loop0 { start := 0#usize, «end» := params.DIM }
        sums row l limb
    ok (cont (iter1, sums1))

/-- [pingo::relation::turn]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize) (w : Array Std.U64 4#usize)
  (row : Slice Std.I32) :
  Result (Array (Array Std.I64 257#usize) 9#usize)
  := do
  loop
    (fun (iter1, sums1) => relation.turn_loop0_loop0.body w row iter1 sums1)
    (iter, sums)

/-- [pingo::relation::turn]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.turn_loop0.body
  (k : Slice field.Fe) (rotation : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    257#usize) 9#usize)) (Array (Array Std.I64 257#usize) 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let f ← Slice.index_usize k i
    let w ← field.Fe.words f
    let i1 ← i * params.DIM
    let i2 ← i + 1#usize
    let i3 ← i2 * params.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I32) rotation { start := i1, «end» := i3 }
    let sums1 ←
      relation.turn_loop0_loop0 { start := 0#usize, «end» := relation.LIMBS }
        sums w row
    ok (cont (iter1, sums1))

/-- [pingo::relation::turn]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.turn_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.Fe)
  (rotation : Slice Std.I32) (sums : Array (Array Std.I64 257#usize) 9#usize) :
  Result (Array (Array Std.I64 257#usize) 9#usize)
  := do
  loop
    (fun (iter1, sums1) => relation.turn_loop0.body k rotation iter1 sums1)
    (iter, sums)

/-- [pingo::relation::turn]: loop body 4:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.turn_loop1_loop0.body
  (sums : Array (Array Std.I64 257#usize) 9#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 8#usize)
  (carry : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × Std.I128) ((Array Std.U64 8#usize) × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, carry))
  | some l =>
    let a ← Array.index_usize sums l
    let i ← Array.index_usize a p
    let i1 ← lift (IScalar.cast .I128 i)
    let carry1 ← carry + i1
    let i2 ← 1#i128 <<< relation.LIMB
    let i3 ← i2 - 1#i128
    let i4 ← lift (carry1 &&& i3)
    let i5 ← lift (IScalar.hcast .U128 i4)
    let i6 ← relation.LIMB * l
    let i7 ← i6 % 64#usize
    let digit ← i5 <<< i7
    let i8 ← lift (UScalar.cast .U64 digit)
    let i9 ← relation.LIMB * l
    let i10 ← i9 / 64#usize
    let i11 ← Array.index_usize words i10
    let i12 ← lift (i11 ||| i8)
    let words1 ← Array.update words i10 i12
    let i13 ← digit >>> 64#i32
    let i14 ← lift (UScalar.cast .U64 i13)
    let i15 ← relation.LIMB * l
    let i16 ← i15 / 64#usize
    let i17 ← i16 + 1#usize
    let i18 ← Array.index_usize words1 i17
    let i19 ← lift (i18 ||| i14)
    let a1 ← Array.update words1 i17 i19
    let carry2 ← carry1 >>> relation.LIMB
    ok (cont (iter1, a1, carry2))

/-- [pingo::relation::turn]: loop 4:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.turn_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize) (p : Std.Usize)
  (words : Array Std.U64 8#usize) (carry : Std.I128) :
  Result ((Array Std.U64 8#usize) × Std.I128)
  := do
  loop
    (fun (iter1, words1, carry1) => relation.turn_loop1_loop0.body sums p iter1
      words1 carry1)
    (iter, words, carry)

/-- [pingo::relation::turn]: loop body 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.turn_loop1.body
  (sums : Array (Array Std.I64 257#usize) 9#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let words := Array.repeat 8#usize 0#u64
    let (words1, carry) ←
      relation.turn_loop1_loop0 { start := 0#usize, «end» := relation.LIMBS }
        sums p words 0#i128
    let f ← field.Fe.of_wide words1
    let i ← carry * 1216#i128
    let f1 ← field.Fe.signed i
    let f2 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
    let out1 ← alloc.vec.Vec.push out f2
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) words1
    ok (cont (iter1, out1))

/-- [pingo::relation::turn]: loop 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.turn_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 257#usize) 9#usize)
  (out : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, out1) => relation.turn_loop1.body sums iter1 out1)
    (iter, out)

/-- [pingo::relation::turn]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.turn
  (k : Slice field.Fe) (rotation : Slice Std.I32) :
  Result (alloc.vec.Vec field.Fe)
  := do
  let a := Array.repeat 257#usize 0#i64
  let sums := Array.repeat 9#usize a
  let sums1 ←
    relation.turn_loop0 { start := 0#usize, «end» := params.DIM } k rotation
      sums
  let out := alloc.vec.Vec.with_capacity field.Fe params.DIM
  let out1 ←
    relation.turn_loop1 { start := 0#usize, «end» := params.DIM } sums1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 257#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) sums1
  ok out1

/-- [pingo::relation::{impl core::ops::drop::Drop for pingo::relation::Claim}::drop]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.Claim.Insts.CoreOpsDropDrop.drop
  (self : relation.Claim) : Result relation.Claim := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.y
  let f ← field.Fe.Insts.ZeroizeZeroize.zeroize self.z
  ok { x := v, y := v1, z := f }

/-- Trait implementation: [pingo::relation::{impl core::ops::drop::Drop for pingo::relation::Claim}]
    Source: 'glaze/shared/src/relation.rs' -/
@[reducible]
def _root_.pingo.relation.Claim.Insts.CoreOpsDropDrop : core.ops.drop.Drop relation.Claim
  := {
  drop := relation.Claim.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::relation::claim]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop0.body
  (kappa : Slice field.Fe) (iter : core.ops.range.Range Std.Usize)
  (full : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done full)
  | some t =>
    let f ← Slice.index_usize kappa t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        full t
    let f1 ← Slice.index_usize kappa t
    let f2 ← field.Fe.Insts.CoreOpsArithNegFe.neg f1
    let full1 := index_mut_back f
    let i ← 256#usize - t
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        full1 i
    let full2 := index_mut_back1 f2
    ok (cont (iter1, full2))

/-- [pingo::relation::claim]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Slice field.Fe)
  (full : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, full1) => relation.claim_loop0.body kappa iter1 full1)
    (iter, full)

/-- [pingo::relation::claim]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop1.body
  (b : Slice field.Fe) (x : Slice field.Fe) (turned : alloc.vec.Vec field.Fe)
  (norm : field.Fe) (iter : core.ops.range.Range Std.Usize)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe)) ((alloc.vec.Vec field.Fe) ×
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let f ← Slice.index_usize x i
    let xs1 ← alloc.vec.Vec.push xs f
    let f1 ← Slice.index_usize x i
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul norm f1
    let f3 ← Slice.index_usize b relation.rule.PRODUCT
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        turned i
    let f5 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f3 f4
    let f6 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f2 f5
    let ys1 ← alloc.vec.Vec.push ys f6
    ok (cont (iter1, xs1, ys1))

/-- [pingo::relation::claim]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice field.Fe)
  (x : Slice field.Fe) (turned : alloc.vec.Vec field.Fe)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe) (norm : field.Fe)
  :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, xs1, ys1) => relation.claim_loop1.body b x turned norm iter1
      xs1 ys1)
    (iter, xs, ys)

/-- [pingo::relation::claim]: loop body 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop2.body
  (kappa : Slice field.Fe) (form : alloc.vec.Vec field.Fe) (pads : field.Fe)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe)) ((alloc.vec.Vec field.Fe) ×
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some t =>
    let f ← Slice.index_usize kappa t
    let xs1 ← alloc.vec.Vec.push xs f
    if t = 0#usize
    then
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
          form t
      let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul pads f1
      let ys1 ← alloc.vec.Vec.push ys f2
      ok (cont (iter1, xs1, ys1))
    else
      let pads1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add pads pads
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
          form t
      let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul pads1 f1
      let ys1 ← alloc.vec.Vec.push ys f2
      ok (cont (iter1, xs1, ys1))

/-- [pingo::relation::claim]: loop 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop2
  (iter : core.ops.range.Range Std.Usize) (kappa : Slice field.Fe)
  (form : alloc.vec.Vec field.Fe) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) (pads : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, xs1, ys1) => relation.claim_loop2.body kappa form pads iter1
      xs1 ys1)
    (iter, xs, ys)

/-- [pingo::relation::claim]: loop body 4:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop3_loop0.body
  (x : Slice field.Fe) (signs : Array (Std.I32 × field.Fe) 5#usize)
  (g : Std.Usize) (iter : core.ops.range.Range Std.I32)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × Std.Usize) ((alloc.vec.Vec field.Fe)
    × (alloc.vec.Vec field.Fe) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (xs, ys, next))
  | some _ =>
    let f ← Slice.index_usize x next
    let xs1 ← alloc.vec.Vec.push xs f
    let (_, f1) ← Array.index_usize signs g
    let f2 ← Slice.index_usize x next
    let f3 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f2
    let ys1 ← alloc.vec.Vec.push ys f3
    let next1 ← next + 1#usize
    ok (cont (iter1, xs1, ys1, next1))

/-- [pingo::relation::claim]: loop 4:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop3_loop0
  (iter : core.ops.range.Range Std.I32) (x : Slice field.Fe)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe)
  (signs : Array (Std.I32 × field.Fe) 5#usize) (next : Std.Usize)
  (g : Std.Usize) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × Std.Usize)
  := do
  loop
    (fun (iter1, xs1, ys1, next1) => relation.claim_loop3_loop0.body x signs g
      iter1 xs1 ys1 next1)
    (iter, xs, ys, next)

/-- [pingo::relation::claim]: loop body 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop3.body
  (x : Slice field.Fe) (signs : Array (Std.I32 × field.Fe) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × Std.Usize) ((alloc.vec.Vec field.Fe)
    × (alloc.vec.Vec field.Fe) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys, next))
  | some g =>
    let (i, _) ← Array.index_usize signs g
    let (xs1, ys1, next1) ←
      relation.claim_loop3_loop0 { start := 0#i32, «end» := i } x xs ys signs
        next g
    ok (cont (iter1, xs1, ys1, next1))

/-- [pingo::relation::claim]: loop 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop3
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fe)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe)
  (signs : Array (Std.I32 × field.Fe) 5#usize) (next : Std.Usize) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × Std.Usize)
  := do
  loop
    (fun (iter1, xs1, ys1, next1) => relation.claim_loop3.body x signs iter1
      xs1 ys1 next1)
    (iter, xs, ys, next)

/-- [pingo::relation::claim]: loop body 5:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop4.body
  (b : Slice field.Fe) (iter : core.array.iter.IntoIter field.Fe 3#usize)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.array.iter.IntoIter field.Fe 3#usize) ×
    (alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe)) ((alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done (xs, ys))
  | some v =>
    let xs1 ← alloc.vec.Vec.push xs v
    let f ← Slice.index_usize b relation.rule.BOUND
    let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f v
    let ys1 ← alloc.vec.Vec.push ys f1
    ok (cont (iter1, xs1, ys1))

/-- [pingo::relation::claim]: loop 5:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop4
  (iter : core.array.iter.IntoIter field.Fe 3#usize) (b : Slice field.Fe)
  (xs : alloc.vec.Vec field.Fe) (ys : alloc.vec.Vec field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, xs1, ys1) => relation.claim_loop4.body b iter1 xs1 ys1)
    (iter, xs, ys)

/-- [pingo::relation::claim]: loop body 6:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop5.body
  (x : Slice field.Fe) (iter : core.ops.range.Range Std.Usize)
  (first : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe) field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some l =>
    let i ← params.at.SHELL + l
    let i1 ← i - 1#usize
    let f ← Slice.index_usize x i1
    let first1 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub first f
    ok (cont (iter1, first1))

/-- [pingo::relation::claim]: loop 6:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop5
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fe)
  (first : field.Fe) :
  Result field.Fe
  := do
  loop
    (fun (iter1, first1) => relation.claim_loop5.body x iter1 first1)
    (iter, first)

/-- [pingo::relation::claim]: loop body 7:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop6.body
  (b : Slice field.Fe) (x : Slice field.Fe) (first : field.Fe)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) (z : field.Fe) (bound : field.Fe)
  («end» : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe × field.Fe)
    ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe
    × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys, z, bound, «end»))
  | some l =>
    let e ←
      if l = 0#usize
      then ok first
      else
        do
        let i ← params.at.SHELL + l
        let i1 ← i - 1#usize
        Slice.index_usize x i1
    let i ← relation.rule.SHELL + l
    let f ← Slice.index_usize b i
    let weighed ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f e
    let xs1 ← alloc.vec.Vec.push xs e
    let ys1 ← alloc.vec.Vec.push ys weighed
    let z1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add z weighed
    let a ← params.TAILS
    let i1 ← Array.index_usize a l
    let i2 ← i1 - 1#u64
    let f1 ← field.Fe.small i2
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 e
    let bound1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add bound f2
    let i3 ← Array.index_usize params.ENDS l
    let i4 ← lift (IScalar.hcast .U64 i3)
    let f3 ← field.Fe.small i4
    let f4 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f3 e
    let end1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add «end» f4
    ok (cont (iter1, xs1, ys1, z1, bound1, end1))

/-- [pingo::relation::claim]: loop 7:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop6
  (iter : core.ops.range.Range Std.Usize) (b : Slice field.Fe)
  (x : Slice field.Fe) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) (z : field.Fe) (first : field.Fe)
  (bound : field.Fe) («end» : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe ×
    field.Fe × field.Fe)
  := do
  loop
    (fun (iter1, xs1, ys1, z1, bound1, end1) => relation.claim_loop6.body b x
      first iter1 xs1 ys1 z1 bound1 end1)
    (iter, xs, ys, z, bound, «end»)

/-- [pingo::relation::claim]: loop body 8:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.claim_loop7.body
  (b : Slice field.Fe) (x : Slice field.Fe) (sums : Slice field.Fe)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) (z : field.Fe) (score1 : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe) ((alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys, z, score1))
  | some l =>
    let f ← Slice.index_usize sums l
    let i ← params.at.HALVES + l
    let f1 ← Slice.index_usize x i
    let f2 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let i1 ← params.at.HALVES + l
    let f3 ← Slice.index_usize x i1
    let beta ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f2 f3
    let i2 ← relation.rule.BIT + l
    let f4 ← Slice.index_usize b i2
    let weighed ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f4 beta
    let xs1 ← alloc.vec.Vec.push xs beta
    let ys1 ← alloc.vec.Vec.push ys weighed
    let z1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add z weighed
    let i3 ← 1#u64 <<< l
    let f5 ← field.Fe.small i3
    let f6 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f5 beta
    let score2 ← field.Fe.Insts.CoreOpsArithAddFeFe.add score1 f6
    ok (cont (iter1, xs1, ys1, z1, score2))

/-- [pingo::relation::claim]: loop 8:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.claim_loop7
  (iter : core.ops.range.Range Std.Usize) (b : Slice field.Fe)
  (x : Slice field.Fe) (sums : Slice field.Fe) (xs : alloc.vec.Vec field.Fe)
  (ys : alloc.vec.Vec field.Fe) (z : field.Fe) (score1 : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe ×
    field.Fe)
  := do
  loop
    (fun (iter1, xs1, ys1, z1, score2) => relation.claim_loop7.body b x sums
      iter1 xs1 ys1 z1 score2)
    (iter, xs, ys, z, score1)

/-- [pingo::relation::claim]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.claim
  (d : params.Derived) (st : relation.Statement) (b : Slice field.Fe)
  (x : Slice field.Fe) (kappa : Slice field.Fe) (sums : Slice field.Fe)
  (x0 : field.Fe) :
  Result relation.Claim
  := do
  let four ← field.Fe.small 4#u64
  let radius ← Slice.index_usize x params.at.RADIUS
  let pad ← Slice.index_usize x params.at.PAD
  let product ← Slice.index_usize x params.at.PRODUCT
  let gap ← Slice.index_usize x params.at.GAP
  let full ←
    alloc.vec.from_elem field.Fe.Insts.CoreCloneClone field.Fe.ZERO 256#usize
  let f ← Slice.index_usize kappa 0#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
      full 0#usize
  let full1 := index_mut_back f
  let full2 ←
    relation.claim_loop0 { start := 1#usize, «end» := params.KAPPA } kappa
      full1
  let s := alloc.vec.Vec.deref full2
  let k ← relation.spin s st.c 256#usize
  let s1 := alloc.vec.Vec.deref k
  let a ← glaze.ring.adjoint_int st.c
  let form ← relation.spin s1 a params.KAPPA
  let k1 ← alloc.vec.Vec.push k pad
  let s2 := alloc.vec.Vec.deref k1
  let turned ← relation.turn s2 st.rotation
  let i ← relation.WIDTH
  let xs := alloc.vec.Vec.with_capacity field.Fe i
  let i1 ← relation.WIDTH
  let ys := alloc.vec.Vec.with_capacity field.Fe i1
  let f1 ← Slice.index_usize b relation.rule.NORM
  let norm ← field.Fe.Insts.CoreOpsArithMulFeFe.mul four f1
  let (xs1, ys1) ←
    relation.claim_loop1 { start := 0#usize, «end» := params.DIM } b x turned
      xs ys norm
  let f2 ← Slice.index_usize b relation.rule.PAD_LONG
  let f3 ← Slice.index_usize b relation.rule.PAD_SHORT
  let f4 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f2 f3
  let pads ← field.Fe.Insts.CoreOpsArithMulFeFe.mul four f4
  let (xs2, ys2) ←
    relation.claim_loop2 { start := 0#usize, «end» := params.KAPPA } kappa form
      xs1 ys1 pads
  let xs3 ← alloc.vec.Vec.push xs2 pad
  let f5 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul pads pad
  let ys3 ← alloc.vec.Vec.push ys2 f5
  let f6 ← Slice.index_usize b relation.rule.NORM
  let f7 ← Slice.index_usize b relation.rule.RANK
  let f8 ← field.Fe.Insts.CoreOpsArithNegFe.neg f7
  let f9 ← Slice.index_usize b relation.rule.RADIUS
  let f10 ← field.Fe.Insts.CoreOpsArithNegFe.neg f9
  let f11 ← Slice.index_usize b relation.rule.PAD_LONG
  let f12 ← Slice.index_usize b relation.rule.PAD_SHORT
  let f13 ← field.Fe.Insts.CoreOpsArithNegFe.neg f12
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [
        (3#i32, f6), (4#i32, f8), (3#i32, f10), (3#i32, f11), (3#i32, f13)
        ]))
  let i2 := Slice.len s3
  let (xs4, ys4, next) ←
    relation.claim_loop3 { start := 0#usize, «end» := i2 } x xs3 ys3
      (Array.make 5#usize [
        (3#i32, f6), (4#i32, f8), (3#i32, f10), (3#i32, f11), (3#i32, f13)
        ]) params.at.SQUARES
  let f14 ← Slice.index_usize x next
  let i3 ← next + 1#usize
  let f15 ← Slice.index_usize x i3
  let iter ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 3#usize [ gap, f14, f15 ])
  let (xs5, ys5) ← relation.claim_loop4 iter b xs4 ys4
  let i4 ← lift (IScalar.cast .I128 d.b)
  let i5 ← lift (IScalar.cast .I128 d.b)
  let b2 ← i4 * i5
  let tolerance ← field.Fe.signed d.tolerance
  let f16 ← Slice.index_usize b relation.rule.NORM
  let i6 ← relation.NORM
  let i7 ← 4#i64 * i6
  let i8 ← relation.NORM
  let i9 ← i7 * i8
  let i10 ← i9 + 1#i64
  let i11 ← lift (IScalar.hcast .U64 i10)
  let f17 ← field.Fe.small i11
  let f18 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f16 f17
  let f19 ← Slice.index_usize b relation.rule.RANK
  let f20 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f18 f19
  let f21 ← Slice.index_usize b relation.rule.RADIUS
  let f22 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f20 f21
  let f23 ← Slice.index_usize b relation.rule.PAD_LONG
  let i12 ← 4#i128 * b2
  let i13 ← i12 + 1#i128
  let f24 ← field.Fe.signed i13
  let f25 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f23 f24
  let f26 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f22 f25
  let f27 ← Slice.index_usize b relation.rule.PAD_SHORT
  let i14 ← 4#i128 * b2
  let i15 ← i14 - 1#i128
  let f28 ← field.Fe.signed i15
  let f29 ← field.Fe.small 8#u64
  let f30 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f29 pad
  let f31 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f28 f30
  let f32 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f27 f31
  let f33 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f26 f32
  let f34 ← Slice.index_usize b relation.rule.PRODUCT
  let f35 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f34 product
  let f36 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f33 f35
  let f37 ← Slice.index_usize b relation.rule.BOUND
  let f38 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul tolerance tolerance
  let i16 ← next + 2#usize
  let f39 ← Slice.index_usize x i16
  let f40 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f38 f39
  let f41 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f37 f40
  let z ← field.Fe.Insts.CoreOpsArithAddFeFe.add f36 f41
  let first ←
    relation.claim_loop5 { start := 1#usize, «end» := params.SHELLS } x
      field.Fe.ONE
  let (xs6, ys6, z1, bound, «end») ←
    relation.claim_loop6 { start := 0#usize, «end» := params.SHELLS } b x xs5
      ys5 z first field.Fe.ZERO field.Fe.ZERO
  let i17 ← lift (UScalar.cast .U64 st.sent)
  let f42 ← field.Fe.small i17
  let i18 ← 1#u64 <<< params.SCORE_BITS
  let f43 ← field.Fe.small i18
  let f44 ← Slice.index_usize x params.at.CARRY
  let f45 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f43 f44
  let score1 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f42 f45
  let (xs7, ys7, z2, score2) ←
    relation.claim_loop7 { start := 0#usize, «end» := params.SCORE_BITS } b x
      sums xs6 ys6 z1 score1
  let f46 ← Slice.index_usize b relation.rule.GAP
  let i19 ← 1#u64 <<< 63#i32
  let f47 ← field.Fe.small i19
  let f48 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f47 score2
  let f49 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub gap f48
  let f50 ← field.Fe.signed d.half
  let f51 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f49 f50
  let f52 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f46 f51
  let z3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add z2 f52
  let f53 ← Slice.index_usize x params.at.U
  let f54 ← field.Fe.small st.shift
  let f55 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f53 f54
  let i20 ← 1#u64 <<< params.RANK_BITS
  let f56 ← field.Fe.small i20
  let f57 ← Slice.index_usize x params.at.WRAP
  let f58 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f56 f57
  let rank ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f55 f58
  let xs8 ← alloc.vec.Vec.push xs7 rank
  let f59 ← Slice.index_usize b relation.rule.RANK
  let f60 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul four f59
  let f61 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub bound rank
  let f62 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f60 f61
  let ys8 ← alloc.vec.Vec.push ys7 f62
  let xs9 ← alloc.vec.Vec.push xs8 radius
  let f63 ← Slice.index_usize b relation.rule.RADIUS
  let f64 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul four f63
  let f65 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub «end» radius
  let f66 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f64 f65
  let f67 ← Slice.index_usize b relation.rule.GAP
  let f68 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f67 product
  let f69 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f66 f68
  let ys9 ← alloc.vec.Vec.push ys8 f69
  let xs10 ← alloc.vec.Vec.push xs9 x0
  let ys10 ← alloc.vec.Vec.push ys9 field.Fe.ZERO
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      full2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize k1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      form
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      turned
  ok { x := xs10, y := ys10, z := z3 }

/-- [pingo::relation::opening]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.opening
  (st : relation.Statement) (masked : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let a ← lift (core.num.U16.to_le_bytes st.sent)
  let s1 ← lift (Array.to_slice a)
  let s2 ←
    lift (Array.to_slice (Array.make 4#usize [ s, st.name, s1, masked ]))
  hash.xof relation.LABEL s2

/-- [pingo::relation::first]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.first_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some _ =>
    let (f, s1) ← hash.field s
    let b1 ← alloc.vec.Vec.push b f
    ok (cont (iter1, s1, b1))

/-- [pingo::relation::first]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.first_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, s1, b1) => relation.first_loop.body iter1 s1 b1)
    (iter, s, b)

/-- [pingo::relation::first]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.first
  (st : relation.Statement) (masked : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec field.Fe))
  := do
  let s ← relation.opening st masked
  let h := Array.repeat 64#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let b := alloc.vec.Vec.with_capacity field.Fe relation.EQUATIONS
  let h1 := to_slice_mut_back s3
  let b1 ←
    relation.first_loop { start := 0#usize, «end» := relation.EQUATIONS } s2 b
  ok (h1, b1)

/-- [pingo::relation::as_bytes]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.as_bytes_loop.body
  (masked : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize masked i
    let a ← lift (core.num.I128.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::relation::as_bytes]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.as_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.I128)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => relation.as_bytes_loop.body masked iter1 out1)
    (iter, out)

/-- [pingo::relation::as_bytes]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.as_bytes
  (masked : Slice Std.I128) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len masked
  let i1 ← 16#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len masked
  relation.as_bytes_loop { start := 0#usize, «end» := i2 } masked out

/-- [pingo::relation::level]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.level
  (l : Std.Usize) (h : Array Std.U8 64#usize) (low : field.Fe)
  (high : field.Fe) :
  Result (field.Fe × (Array Std.U8 64#usize))
  := do
  let i ← lift (UScalar.cast .U8 l)
  let i1 ← i + 1#u8
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) h ()
  let a ← field.Fe.encode low
  let s2 ← lift (Array.to_slice a)
  let a1 ← field.Fe.encode high
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let s5 ← hash.xof relation.LABEL s4
  let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s7, s8) ← mldsa.keccak.Stream.squeeze s5 s6
  let (f, _) ← hash.field s7
  let h1 := to_slice_mut_back s8
  ok (f, h1)

/-- [pingo::relation::fold_down]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.fold_down_loop0_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe) (at0 : field.Fe)
  (at2 : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe) ((alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, at0, at2))
  | some i =>
    let i1 ← m + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let dx ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let i2 ← m + i
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1
        i2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 i
    let dy ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f2 f3
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 i
    let f6 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f4 f5
    let at01 ← field.Fe.Insts.CoreOpsArithAddFeFe.add at0 f6
    let i3 ← m + i
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i3
    let f8 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f7 dx
    let i4 ← m + i
    let f9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1
        i4
    let f10 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f9 dy
    let f11 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f8 f10
    let at21 ← field.Fe.Insts.CoreOpsArithAddFeFe.add at2 f11
    let i5 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v i5
    let i6 ← m + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v1 i6
    let v2 := index_mut_back1 dy
    let v3 := index_mut_back dx
    ok (cont (iter1, v3, v2, at01, at21))

/-- [pingo::relation::fold_down]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.fold_down_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (m : Std.Usize) (at0 : field.Fe)
  (at2 : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe ×
    field.Fe)
  := do
  loop
    (fun (iter1, v2, v3, at01, at21) => relation.fold_down_loop0_loop0.body m
      iter1 v2 v3 at01 at21)
    (iter, v, v1, at0, at2)

/-- [pingo::relation::fold_down]: loop body 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.fold_down_loop0_loop1.body
  (m : Std.Usize) (coin1 : field.Fe) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe)) ((alloc.vec.Vec field.Fe) ×
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let i1 ← m + i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i1
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul coin1 f1
    let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 i
    let i2 ← m + i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1
        i2
    let f6 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul coin1 f5
    let f7 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f4 f6
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v1 i
    let v2 := index_mut_back1 f7
    let v3 := index_mut_back f3
    ok (cont (iter1, v3, v2))

/-- [pingo::relation::fold_down]: loop 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.fold_down_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (m : Std.Usize) (coin1 : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, v2, v3) => relation.fold_down_loop0_loop1.body m coin1 iter1
      v2 v3)
    (iter, v, v1)

/-- [pingo::relation::fold_down]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.fold_down_loop0.body
  (fold : Slice field.Fe) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe)
  (h : Array Std.U8 64#usize) (out : Array field.Fe 19#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × (Array Std.U8 64#usize) × (Array
    field.Fe 19#usize)) ((alloc.vec.Vec field.Fe) × (Array field.Fe 19#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some l =>
    let i ← l + 1#usize
    let i1 ← relation.WIDTH
    let m ← i1 >>> i
    let (v2, v3, at0, at2) ←
      relation.fold_down_loop0_loop0 { start := 0#usize, «end» := m } v v1 m
        field.Fe.ZERO field.Fe.ZERO
    let i2 ← 2#usize * l
    let f ← Slice.index_usize fold i2
    let f1 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub at0 f
    let f2 ← ct.open field.Fe.Insts.CoreMarkerCopy f1
    let i3 ← 2#usize * l
    let out1 ← Array.update out i3 f2
    let i4 ← 2#usize * l
    let i5 ← i4 + 1#usize
    let f3 ← Slice.index_usize fold i5
    let f4 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub at2 f3
    let f5 ← ct.open field.Fe.Insts.CoreMarkerCopy f4
    let i6 ← 2#usize * l
    let i7 ← i6 + 1#usize
    let out2 ← Array.update out1 i7 f5
    let i8 ← 2#usize * l
    let f6 ← Array.index_usize out2 i8
    let i9 ← 2#usize * l
    let i10 ← i9 + 1#usize
    let f7 ← Array.index_usize out2 i10
    let (coin1, h1) ← relation.level l h f6 f7
    let (v4, v5) ←
      relation.fold_down_loop0_loop1 { start := 0#usize, «end» := m } v2 v3 m
        coin1
    ok (cont (iter1, v4, v5, h1, out2))

/-- [pingo::relation::fold_down]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.fold_down_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (h : Array Std.U8 64#usize)
  (fold : Slice field.Fe) (out : Array field.Fe 19#usize) :
  Result ((alloc.vec.Vec field.Fe) × (Array field.Fe 19#usize))
  := do
  loop
    (fun (iter1, v2, v3, h1, out1) => relation.fold_down_loop0.body fold iter1
      v2 v3 h1 out1)
    (iter, v, v1, h, out)

/-- [pingo::relation::fold_down]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.fold_down
  (c : relation.Claim) (h : Array Std.U8 64#usize) (fold : Slice field.Fe) :
  Result (Array field.Fe 19#usize)
  := do
  let i ← relation.WIDTH
  let v ←
    alloc.vec.Vec.resize field.Fe.Insts.CoreCloneClone c.x i field.Fe.ZERO
  let i1 ← relation.WIDTH
  let v1 ←
    alloc.vec.Vec.resize field.Fe.Insts.CoreCloneClone c.y i1 field.Fe.ZERO
  let out := Array.repeat 19#usize field.Fe.ZERO
  let (v2, out1) ←
    relation.fold_down_loop0 { start := 0#usize, «end» := relation.LEVELS } v
      v1 h fold out
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v2
      0#usize
  let f1 ← ct.open field.Fe.Insts.CoreMarkerCopy f
  let i2 ← 2#usize * relation.LEVELS
  Array.update out1 i2 f1

/-- [pingo::relation::check]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.check_loop0.body
  (folding : Array field.Fe 19#usize) (fold : Slice field.Fe) (half : field.Fe)
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  (coins : Array field.Fe 9#usize) (z : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × (Array field.Fe 9#usize) × field.Fe) ((Array Std.U8 64#usize) ×
    (Array field.Fe 9#usize) × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, coins, z))
  | some l =>
    let i ← 2#usize * l
    let f ← Array.index_usize folding i
    let i1 ← 2#usize * l
    let i2 ← i1 + 1#usize
    let f1 ← Array.index_usize folding i2
    let (t, h1) ← relation.level l h f f1
    let i3 ← 2#usize * l
    let f2 ← Array.index_usize folding i3
    let i4 ← 2#usize * l
    let f3 ← Slice.index_usize fold i4
    let at0 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f2 f3
    let i5 ← 2#usize * l
    let i6 ← i5 + 1#usize
    let f4 ← Array.index_usize folding i6
    let i7 ← 2#usize * l
    let i8 ← i7 + 1#usize
    let f5 ← Slice.index_usize fold i8
    let at2 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f4 f5
    let t1 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub t field.Fe.ONE
    let f6 ← field.Fe.small 2#u64
    let t2 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub t f6
    let f7 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul t1 t2
    let f8 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f7 half
    let f9 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f8 at0
    let f10 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul t t2
    let f11 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub z at0
    let f12 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f10 f11
    let f13 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f9 f12
    let f14 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul t t1
    let f15 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f14 half
    let f16 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f15 at2
    let z1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f13 f16
    let a ← Array.update coins l t
    ok (cont (iter1, h1, a, z1))

/-- [pingo::relation::check]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.check_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  (folding : Array field.Fe 19#usize) (fold : Slice field.Fe) (half : field.Fe)
  (coins : Array field.Fe 9#usize) (z : field.Fe) :
  Result ((Array Std.U8 64#usize) × (Array field.Fe 9#usize) × field.Fe)
  := do
  loop
    (fun (iter1, h1, coins1, z1) => relation.check_loop0.body folding fold half
      iter1 h1 coins1 z1)
    (iter, h, coins, z)

/-- [pingo::relation::check]: loop body 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.check_loop1_loop0.body
  (coins : Array field.Fe 9#usize) (l : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights i
    let f1 ← Array.index_usize coins l
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let i1 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights i1
    let weights1 := index_mut_back f2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights1 i
    let i2 ← m + i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights1 i2
    let f5 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f3 f4
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights1 i
    let weights2 := index_mut_back1 f5
    ok (cont (iter1, weights2))

/-- [pingo::relation::check]: loop 2:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.check_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : Array field.Fe 9#usize)
  (weights : alloc.vec.Vec field.Fe) (l : Std.Usize) (m : Std.Usize) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, weights1) => relation.check_loop1_loop0.body coins l m iter1
      weights1)
    (iter, weights)

/-- [pingo::relation::check]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.check_loop1.body
  (coins : Array field.Fe 9#usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (weights : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done weights)
  | some l =>
    let i ← l + 1#usize
    let i1 ← relation.WIDTH
    let m ← i1 >>> i
    let weights1 ←
      relation.check_loop1_loop0 { start := 0#usize, «end» := m } coins weights
        l m
    ok (cont (iter1, weights1))

/-- [pingo::relation::check]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.check_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (coins : Array field.Fe 9#usize) (weights : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, weights1) => relation.check_loop1.body coins iter1 weights1)
    (iter, weights)

/-- [pingo::relation::check]: loop body 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.check_loop2.body
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe)
  (weights : alloc.vec.Vec field.Fe) (iter : core.ops.range.Range Std.Usize)
  (x : field.Fe) (y : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × field.Fe)
    (field.Fe × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights p
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v p
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let x1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add x f2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe)
        weights p
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 p
    let f5 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f3 f4
    let y1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add y f5
    ok (cont (iter1, x1, y1))

/-- [pingo::relation::check]: loop 3:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.check_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (weights : alloc.vec.Vec field.Fe)
  (x : field.Fe) (y : field.Fe) :
  Result (field.Fe × field.Fe)
  := do
  loop
    (fun (iter1, x1, y1) => relation.check_loop2.body v v1 weights iter1 x1 y1)
    (iter, x, y)

/-- [pingo::relation::check]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.check
  (c : relation.Claim) (h : Array Std.U8 64#usize)
  (folding : Array field.Fe 19#usize) (fold : Slice field.Fe) :
  Result field.Fe
  := do
  let i ← core.num.U64.MAX - 8#u64
  let i1 ← core.num.U64.MAX >>> 2#i32
  let half ←
    field.Fe.of_words
      (Array.make 4#usize [ i, core.num.U64.MAX, core.num.U64.MAX, i1 ])
  let coins := Array.repeat 9#usize field.Fe.ZERO
  let (h1, coins1, z) ←
    relation.check_loop0 { start := 0#usize, «end» := relation.LEVELS } h
      folding fold half coins c.z
  let i2 ← relation.WIDTH
  let weights ←
    alloc.vec.from_elem field.Fe.Insts.CoreCloneClone field.Fe.ONE i2
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := relation.LEVELS }
  let weights1 ← relation.check_loop1 iter coins1 weights
  let (x, y) ←
    relation.check_loop2 { start := 0#usize, «end» := relation.PLACES } 
      c.x c.y weights1 field.Fe.ZERO field.Fe.ZERO
  let i3 ← 2#usize * relation.LEVELS
  let sent ← Array.index_usize folding i3
  let i4 ← lift (UScalar.cast .U8 relation.LEVELS)
  let _ ← i4 + 1#u8
  let i5 ← lift (UScalar.cast .U8 relation.LEVELS)
  let i6 ← lift (Std.U8.wrapping_add i5 1#u8)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i6 ]))
  let s1 ← lift (Array.to_slice h1)
  let a ← field.Fe.encode sent
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← hash.xof relation.LABEL s3
  let (gamma, _) ← hash.field s4
  let f ← field.Fe.Insts.CoreOpsArithSubFeFe.sub x sent
  let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul gamma f
  let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul sent y
  let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f1 f2
  field.Fe.Insts.CoreOpsArithSubFeFe.sub f3 z

/-- [pingo::relation::lift]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.lift_loop.body
  (v : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let f ← field.Fe.signed i1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [pingo::relation::lift]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.lift_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I128)
  (out : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, out1) => relation.lift_loop.body v iter1 out1)
    (iter, out)

/-- [pingo::relation::lift]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.lift (v : Slice Std.I128) : Result (alloc.vec.Vec field.Fe) := do
  let i := Slice.len v
  let out := alloc.vec.Vec.with_capacity field.Fe i
  let i1 := Slice.len v
  relation.lift_loop { start := 0#usize, «end» := i1 } v out

/-- [pingo::relation::prove]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.prove_loop0.body
  (kappa : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (k : Array field.Fe 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fe
    128#usize)) (Array field.Fe 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I128 i)
    let f ← field.Fe.signed i1
    let a ← Array.update k t f
    ok (cont (iter1, a))

/-- [pingo::relation::prove]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 128#usize)
  (k : Array field.Fe 128#usize) :
  Result (Array field.Fe 128#usize)
  := do
  loop
    (fun (iter1, k1) => relation.prove_loop0.body kappa iter1 k1)
    (iter, k)

/-- [pingo::relation::prove]: loop body 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.prove_loop1.body
  (sums : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array field.Fe 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fe
    13#usize)) (Array field.Fe 13#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let i ← Array.index_usize sums l
    let i1 ← lift (UScalar.cast .U64 i)
    let f ← field.Fe.small i1
    let a ← Array.update s l f
    ok (cont (iter1, a))

/-- [pingo::relation::prove]: loop 1:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 13#usize)
  (s : Array field.Fe 13#usize) :
  Result (Array field.Fe 13#usize)
  := do
  loop
    (fun (iter1, s1) => relation.prove_loop1.body sums iter1 s1)
    (iter, s)

/-- [pingo::relation::prove]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.prove
  (d : params.Derived) (st : relation.Statement) (entries : Slice Std.I128)
  (kappa : Array Std.I64 128#usize) (sums : Array Std.U16 13#usize)
  (masked : Slice Std.I128) (fold : Slice field.Fe) :
  Result (Array field.Fe 19#usize)
  := do
  let v ← relation.as_bytes masked
  let s := alloc.vec.Vec.deref v
  let (h, b) ← relation.first st s
  let x ← relation.lift entries
  let k := Array.repeat 128#usize field.Fe.ZERO
  let s1 := Array.repeat 13#usize field.Fe.ZERO
  let k1 ←
    relation.prove_loop0 { start := 0#usize, «end» := params.KAPPA } kappa k
  let s2 ←
    relation.prove_loop1 { start := 0#usize, «end» := params.SCORE_BITS } sums
      s1
  let s3 := alloc.vec.Vec.deref b
  let s4 := alloc.vec.Vec.deref x
  let s5 ← lift (Array.to_slice k1)
  let s6 ← lift (Array.to_slice s2)
  let i ← 2#usize * relation.LEVELS
  let f ← Slice.index_usize fold i
  let c ← relation.claim d st s3 s4 s5 s6 f
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize x
  let _ ← Array.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize k1
  let _ ← Array.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize s2
  relation.fold_down c h fold

/-- [pingo::relation::point]: loop body 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.point_loop.body
  (masked : Slice Std.I128) (masks : Slice field.Fe)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize masked i
    let i2 ← params.centre i
    let i3 ← i1 + i2
    let f ← field.Fe.signed i3
    let f1 ← Slice.index_usize masks i
    let f2 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let x1 ← alloc.vec.Vec.push x f2
    ok (cont (iter1, x1))

/-- [pingo::relation::point]: loop 0:
    Source: 'glaze/shared/src/relation.rs' -/
@[rust_loop]
def _root_.pingo.relation.point_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.I128)
  (masks : Slice field.Fe) (x : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, x1) => relation.point_loop.body masked masks iter1 x1)
    (iter, x)

/-- [pingo::relation::point]:
    Source: 'glaze/shared/src/relation.rs' -/
def _root_.pingo.relation.point
  (d : params.Derived) (st : relation.Statement) (masked : Slice Std.I128)
  (folding : Array field.Fe 19#usize) (masks : Slice field.Fe)
  (fold : Slice field.Fe) (kappa : Slice field.Fe)
  (sums : Array field.Fe 13#usize) :
  Result field.Fe
  := do
  let v ← relation.as_bytes masked
  let s := alloc.vec.Vec.deref v
  let (h, b) ← relation.first st s
  let i ← params.ENTRIES
  let x := alloc.vec.Vec.with_capacity field.Fe i
  let i1 ← params.ENTRIES
  let x1 ← relation.point_loop { start := 0#usize, «end» := i1 } masked masks x
  let s1 := alloc.vec.Vec.deref b
  let s2 := alloc.vec.Vec.deref x1
  let s3 ← lift (Array.to_slice sums)
  let i2 ← 2#usize * relation.LEVELS
  let f ← Slice.index_usize fold i2
  let c ← relation.claim d st s1 s2 kappa s3 f
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize x1
  relation.check c h folding fold

end pingo
