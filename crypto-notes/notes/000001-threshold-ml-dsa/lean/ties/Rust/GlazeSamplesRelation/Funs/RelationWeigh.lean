-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesRelation.Types
import Rust.GlazeSamplesRelation.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::weigh::rule::BITS]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.BITS : Std.Usize := 0#usize

/-- [glaze_lasting_samples::relation::weigh::rule::BETA]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.BETA : Std.Usize := 10#usize

/-- [glaze_lasting_samples::relation::weigh::rule::SIGN]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.SIGN : Std.Usize := 11#usize

/-- [glaze_lasting_samples::relation::weigh::rule::JOINS]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.JOINS : Std.Usize := 12#usize

/-- [glaze_lasting_samples::relation::weigh::rule::TOP]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.TOP : Std.Usize := 15#usize

/-- [glaze_lasting_samples::relation::weigh::rule::LOW]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.LOW : Std.Usize := 16#usize

/-- [glaze_lasting_samples::relation::weigh::rule::HIGH]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.HIGH : Std.Usize := 17#usize

/-- [glaze_lasting_samples::relation::weigh::rule::NORM]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.NORM : Std.Usize := 18#usize

/-- [glaze_lasting_samples::relation::weigh::rule::KAPPA]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.KAPPA : Std.Usize := 19#usize

/-- [glaze_lasting_samples::relation::weigh::rule::PAD]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.PAD : Std.Usize := 20#usize

/-- [glaze_lasting_samples::relation::weigh::rule::FIRST]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.FIRST : Std.Usize := 21#usize

/-- [glaze_lasting_samples::relation::weigh::rule::SECOND]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.SECOND : Std.Usize := 22#usize

/-- [glaze_lasting_samples::relation::weigh::rule::SCORE]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.SCORE : Std.Usize := 23#usize

/-- [glaze_lasting_samples::relation::weigh::rule::LINK]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.LINK : Std.Usize := 24#usize

/-- [glaze_lasting_samples::relation::weigh::rule::TEST]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.TEST : Std.Usize := 28#usize

/-- [glaze_lasting_samples::relation::weigh::rule::END]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.weigh.rule.END : Result Std.Usize :=
  relation.weigh.rule.TEST + relation.values.ROWS

/-- [glaze_lasting_samples::relation::weigh::folded]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.folded
  (s : Array Std.U128 10#usize) (i : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i1 ← Array.index_usize s i
  let i2 ← i + 5#usize
  let i3 ← Array.index_usize s i2
  let i4 ← i3 <<< 1#i32
  let i5 ← lift (core.num.U128.wrapping_add i1 i4)
  moulin_core.field.Fp.reduce_sum i5

/-- [glaze_lasting_samples::relation::weigh::dot]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.dot_loop0_loop0_loop0.body
  (a : Slice field.K) (b : Slice field.K) (x : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    10#usize)) (Array Std.U128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize s i1
    let k ← Slice.index_usize a x
    let f ← Array.index_usize k i
    let k1 ← Slice.index_usize b x
    let f1 ← Array.index_usize k1 j
    let i3 ← moulin_core.field.Fp.times f f1
    let i4 ← lift (core.num.U128.wrapping_add i2 i3)
    let i5 ← i + j
    let a1 ← Array.update s i5 i4
    ok (cont (iter1, a1))

/-- [glaze_lasting_samples::relation::weigh::dot]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.dot_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.K)
  (b : Slice field.K) (s : Array Std.U128 10#usize) (x : Std.Usize)
  (i : Std.Usize) :
  Result (Array Std.U128 10#usize)
  := do
  loop
    (fun (iter1, s1) => relation.weigh.dot_loop0_loop0_loop0.body a b x i iter1
      s1)
    (iter, s)

/-- [glaze_lasting_samples::relation::weigh::dot]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.dot_loop0_loop0.body
  (a : Slice field.K) (b : Slice field.K) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    10#usize)) (Array Std.U128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ←
      relation.weigh.dot_loop0_loop0_loop0
        { start := 0#usize, «end» := 5#usize } a b s x i
    ok (cont (iter1, s1))

/-- [glaze_lasting_samples::relation::weigh::dot]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.dot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.K)
  (b : Slice field.K) (s : Array Std.U128 10#usize) (x : Std.Usize) :
  Result (Array Std.U128 10#usize)
  := do
  loop
    (fun (iter1, s1) => relation.weigh.dot_loop0_loop0.body a b x iter1 s1)
    (iter, s)

/-- [glaze_lasting_samples::relation::weigh::dot]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.dot_loop0.body
  (a : Slice field.K) (b : Slice field.K)
  (iter : core.ops.range.Range Std.Usize) (s : Array Std.U128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    10#usize)) (Array Std.U128 10#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some x =>
    let s1 ←
      relation.weigh.dot_loop0_loop0 { start := 0#usize, «end» := 5#usize } a b
        s x
    ok (cont (iter1, s1))

/-- [glaze_lasting_samples::relation::weigh::dot]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.dot_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.K)
  (b : Slice field.K) (s : Array Std.U128 10#usize) :
  Result (Array Std.U128 10#usize)
  := do
  loop
    (fun (iter1, s1) => relation.weigh.dot_loop0.body a b iter1 s1)
    (iter, s)

/-- [glaze_lasting_samples::relation::weigh::dot]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.dot
  (a : Slice field.K) (b : Slice field.K) : Result field.K := do
  let s := Array.repeat 10#usize 0#u128
  let i := Slice.len a
  let s1 ← relation.weigh.dot_loop0 { start := 0#usize, «end» := i } a b s
  let f ← relation.weigh.folded s1 0#usize
  let f1 ← relation.weigh.folded s1 1#usize
  let f2 ← relation.weigh.folded s1 2#usize
  let f3 ← relation.weigh.folded s1 3#usize
  let f4 ← relation.weigh.folded s1 4#usize
  ok (Array.make 5#usize [ f, f1, f2, f3, f4 ])

/-- [glaze_lasting_samples::relation::weigh::mul]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.mul (a : field.K) (b : field.K) : Result field.K := do
  field.K.Insts.CoreOpsArithMulKK.mul a b

/-- [glaze_lasting_samples::relation::weigh::times]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.times (a : field.K) (x : Std.I64) : Result field.K := do
  let f ← moulin_core.field.Fp.from_i64 x
  field.K.scale a f

/-- [glaze_lasting_samples::relation::weigh::apply]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.apply_loop0_loop0.body
  (row : Slice Std.I16) (l : Std.Usize) (part : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I32 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    3#usize)) (Array Std.I32 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize sums l
    let i2 ← Slice.index_usize row i
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← Slice.index_usize part i
    let i5 ← lift (IScalar.cast .I32 i4)
    let i6 ← lift (core.num.I32.wrapping_mul i3 i5)
    let i7 ← lift (core.num.I32.wrapping_add i1 i6)
    let a ← Array.update sums l i7
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::relation::weigh::apply]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.apply_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.I16)
  (sums : Array Std.I32 3#usize) (l : Std.Usize) (part : Slice Std.I16) :
  Result (Array Std.I32 3#usize)
  := do
  loop
    (fun (iter1, sums1) => relation.weigh.apply_loop0_loop0.body row l part
      iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::relation::weigh::apply]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.apply_loop0.body
  (limbs : Slice Std.I16) (row : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I32 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    3#usize)) (Array Std.I32 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let i ← l * relation.values.DIM
    let i1 ← l + 1#usize
    let i2 ← i1 * relation.values.DIM
    let part ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) limbs { start := i, «end» := i2 }
    let sums1 ←
      relation.weigh.apply_loop0_loop0
        { start := 0#usize, «end» := relation.values.DIM } row sums l part
    ok (cont (iter1, sums1))

/-- [glaze_lasting_samples::relation::weigh::apply]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.apply_loop0
  (iter : core.ops.range.Range Std.Usize) (limbs : Slice Std.I16)
  (row : Slice Std.I16) (sums : Array Std.I32 3#usize) :
  Result (Array Std.I32 3#usize)
  := do
  loop
    (fun (iter1, sums1) => relation.weigh.apply_loop0.body limbs row iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_samples::relation::weigh::apply]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.apply
  (m : Slice Std.I16) (limbs : Slice Std.I16) (t : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← t * relation.values.DIM
  let i1 ← t + 1#usize
  let i2 ← i1 * relation.values.DIM
  let row ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I16) m { start := i, «end» := i2 }
  let sums := Array.repeat 3#usize 0#i32
  let sums1 ←
    relation.weigh.apply_loop0 { start := 0#usize, «end» := 3#usize } limbs row
      sums
  let i3 ← Array.index_usize sums1 0#usize
  let i4 ← lift (IScalar.cast .I64 i3)
  let i5 ← Array.index_usize sums1 1#usize
  let i6 ← lift (IScalar.cast .I64 i5)
  let i7 ← i6 <<< 15#i32
  let i8 ← lift (core.num.I64.wrapping_add i4 i7)
  let i9 ← Array.index_usize sums1 2#usize
  let i10 ← lift (IScalar.cast .I64 i9)
  let i11 ← i10 <<< 30#i32
  let i12 ← lift (core.num.I64.wrapping_add i8 i11)
  relation.values.residue i12

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop0.body
  (k : Slice field.K) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kappa : zeroize.Zeroizing (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 128#usize))) (zeroize.Zeroizing (Array Std.I64 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let i ← relation.values.at.KAPPA + t
    let k1 ← Slice.index_usize k i
    let f ← Array.index_usize k1 c
    let i1 ← moulin_core.field.Fp.value f
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kappa
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a1 ← Array.update a t i2
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.K)
  (kappa : zeroize.Zeroizing (Array Std.I64 128#usize)) (c : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.I64 128#usize))
  := do
  loop
    (fun (iter1, kappa1) => relation.weigh.Maps.new_loop0_loop0.body k c iter1
      kappa1)
    (iter, kappa)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop1.body
  (c : Std.Usize) (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i ← Array.index_usize a t
    let f ← relation.values.residue i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) out
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K) v
        t
    let a1 ← Array.update k c f
    let v1 := index_mut_back a1
    let s := deref_mut_back v1
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) (c : Std.Usize)
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, out1) => relation.weigh.Maps.new_loop0_loop1.body c kc iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop body 3:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop2.body
  (k : Slice field.K) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (limbs : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I16))) (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some x =>
    let i ← x % relation.values.DIM
    let i1 ← relation.values.at.A + i
    let k1 ← Slice.index_usize k i1
    let f ← Array.index_usize k1 c
    let i2 ← moulin_core.field.Fp.value f
    let i3 ← x / relation.values.DIM
    let i4 ← 15#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (i5 &&& 32767#u64)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) limbs
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I16) v
        x
    let i7 ← lift (UScalar.hcast .I16 i6)
    let v1 := index_mut_back i7
    let limbs1 := deref_mut_back v1
    ok (cont (iter1, limbs1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop 3:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.K)
  (limbs : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (c : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  := do
  loop
    (fun (iter1, limbs1) => relation.weigh.Maps.new_loop0_loop2.body k c iter1
      limbs1)
    (iter, limbs)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop body 4:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop3.body
  (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (limbs : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← x / relation.values.DIM
    let v ← Array.index_usize split i
    let s := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) limbs
    let s1 := alloc.vec.Vec.deref v1
    let i1 ← x % relation.values.DIM
    let f ← relation.weigh.apply s s1 i1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) out
    let i2 ← 256#usize + x
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K)
        v2 i2
    let a ← Array.update k c f
    let v3 := index_mut_back a
    let s2 := deref_mut_back v3
    ok (cont (iter1, s2))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop 4:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0_loop3
  (iter : core.ops.range.Range Std.Usize)
  (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (limbs : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (c : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, out1) => relation.weigh.Maps.new_loop0_loop3.body split limbs
      c iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0.body
  (st : relation.Statement) (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (k : Slice field.K) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (limbs : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (kappa : zeroize.Zeroizing (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I16)) × (zeroize.Zeroizing (Array Std.I64 128#usize)))
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let kappa1 ←
      relation.weigh.Maps.new_loop0_loop0
        { start := 0#usize, «end» := 128#usize } k kappa c
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kappa1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a ()
    let z ← relation.values.whole s
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z
    let a2 ← glaze.ring.mul_sparse st.c a1
    let kc ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a2
    let out1 ←
      relation.weigh.Maps.new_loop0_loop1
        { start := 0#usize, «end» := 256#usize } out c kc
    let i ← 3#usize * relation.values.DIM
    let limbs1 ←
      relation.weigh.Maps.new_loop0_loop2 { start := 0#usize, «end» := i } k
        limbs c
    let i1 ← 2#usize * relation.values.DIM
    let out2 ←
      relation.weigh.Maps.new_loop0_loop3 { start := 0#usize, «end» := i1 }
        split out1 limbs1 c
    ok (cont (iter1, out2, limbs1, kappa1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Maps.new_loop0
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (split : Array (alloc.vec.Vec Std.I16) 2#usize) (k : Slice field.K)
  (out : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (limbs : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (kappa : zeroize.Zeroizing (Array Std.I64 128#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, out1, limbs1, kappa1) => relation.weigh.Maps.new_loop0.body st
      split k iter1 out1 limbs1 kappa1)
    (iter, out, limbs, kappa)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Maps}::new]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Maps.new
  (st : relation.Statement) (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (k : Slice field.K) (coordinates : Std.Usize) :
  Result relation.weigh.Maps
  := do
  let i ← 2#usize * relation.values.DIM
  let i1 ← 256#usize + i
  let v ← alloc.vec.from_elem field.K.Insts.CoreCloneClone field.K.ZERO i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) v
  let i2 ← 3#usize * relation.values.DIM
  let v1 ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i2
  let limbs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes)) v1
  let a := Array.repeat 128#usize 0#i64
  let kappa ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let out1 ←
    relation.weigh.Maps.new_loop0 { start := 0#usize, «end» := coordinates } st
      split k out limbs kappa
  ok out1

/-- [glaze_lasting_samples::relation::weigh::on_products]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.on_products_loop0_loop0.body
  (i : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (c : Array field.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.K
    32#usize)) (Array field.K 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some t =>
    let i1 ← t >>> i
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let k ← Array.index_usize c t
      let i3 ← 1#usize <<< i
      let i4 ← lift (t ^^^ i3)
      let k1 ← Array.index_usize c i4
      let k2 ← field.K.Insts.CoreOpsArithSubKK.sub k k1
      let a ← Array.update c t k2
      ok (cont (iter1, a))
    else ok (cont (iter1, c))

/-- [glaze_lasting_samples::relation::weigh::on_products]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.on_products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array field.K 32#usize)
  (i : Std.I32) :
  Result (Array field.K 32#usize)
  := do
  loop
    (fun (iter1, c1) => relation.weigh.on_products_loop0_loop0.body i iter1 c1)
    (iter, c)

/-- [glaze_lasting_samples::relation::weigh::on_products]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.on_products_loop0.body
  (iter : core.ops.range.Range Std.I32) (c : Array field.K 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array field.K
    32#usize)) (Array field.K 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done c)
  | some i =>
    let c1 ←
      relation.weigh.on_products_loop0_loop0
        { start := 0#usize, «end» := 32#usize } c i
    ok (cont (iter1, c1))

/-- [glaze_lasting_samples::relation::weigh::on_products]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.on_products_loop0
  (iter : core.ops.range.Range Std.I32) (c : Array field.K 32#usize) :
  Result (Array field.K 32#usize)
  := do
  loop
    (fun (iter1, c1) => relation.weigh.on_products_loop0.body iter1 c1)
    (iter, c)

/-- [glaze_lasting_samples::relation::weigh::on_products]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.weigh.on_products
  (c : Array field.K 32#usize) : Result (Array field.K 32#usize) := do
  relation.weigh.on_products_loop0 { start := 0#i32, «end» := 5#i32 } c

/-- [glaze_lasting_samples::relation::weigh::draw]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.draw_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec field.K)) ((alloc.vec.Vec field.K) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, s))
  | some x =>
    let (f, s1) ← glaze_lasting.pairs.draw_p s
    let i ← x / 5#usize
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K)
        out i
    let i1 ← x % 5#usize
    let a ← Array.update k i1 f
    let v := index_mut_back a
    ok (cont (iter1, s1, v))

/-- [glaze_lasting_samples::relation::weigh::draw]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.draw_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec field.K) :
  Result ((alloc.vec.Vec field.K) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, out1) => relation.weigh.draw_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [glaze_lasting_samples::relation::weigh::draw]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.draw
  (s : mldsa.keccak.Stream) (values : Std.Usize) :
  Result ((alloc.vec.Vec field.K) × mldsa.keccak.Stream)
  := do
  let i ← values - relation.values.at.LIMBS
  let i1 ← relation.weigh.rule.END
  let i2 ← i + i1
  let out ← alloc.vec.from_elem field.K.Insts.CoreCloneClone field.K.ZERO i2
  let i3 := alloc.vec.Vec.len out
  let i4 ← 5#usize * i3
  relation.weigh.draw_loop { start := 0#usize, «end» := i4 } s out

/-- [glaze_lasting_samples::relation::weigh::add_row]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.add_row_loop.body
  (half : Std.I32) (row : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 391#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    391#usize)) (Array Std.I64 391#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← lift (IScalar.cast .I64 half)
    let i3 ← Slice.index_usize row i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let i6 ← lift (core.num.I64.wrapping_add i1 i5)
    let a ← Array.update sums i i6
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::relation::weigh::add_row]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 391#usize)
  (half : Std.I32) (row : Slice Std.I16) :
  Result (Array Std.I64 391#usize)
  := do
  loop
    (fun (iter1, sums1) => relation.weigh.add_row_loop.body half row iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_samples::relation::weigh::add_row]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.add_row
  (sums : Array Std.I64 391#usize) (half : Std.I32) (row : Slice Std.I16) :
  Result (Array Std.I64 391#usize)
  := do
  let i ← relation.values.TESTED
  relation.weigh.add_row_loop { start := 0#usize, «end» := i } sums half row

/-- [glaze_lasting_samples::relation::weigh::ends]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.ends
  (rules : Slice field.K) (s : Std.Usize) : Result field.K := do
  let k ← Slice.index_usize rules relation.weigh.rule.HIGH
  let i ← Array.index_usize glaze.tables.HIGH s
  let i1 ← lift (UScalar.hcast .I64 i)
  let k1 ← relation.weigh.times k i1
  let k2 ← Slice.index_usize rules relation.weigh.rule.LOW
  let i2 ← Array.index_usize glaze.tables.LOW s
  let i3 ← lift (UScalar.hcast .I64 i2)
  let k3 ← relation.weigh.times k2 i3
  field.K.Insts.CoreOpsArithSubKK.sub k1 k3

/-- [glaze_lasting_samples::relation::weigh::pick]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.pick
  (h : Std.Usize) (i : Std.Usize) (x : field.K) (d : field.K) :
  Result field.K
  := do
  let i1 ← h >>> i
  let i2 ← lift (i1 &&& 1#usize)
  if i2 = 1#usize
  then ok x
  else ok d

/-- [glaze_lasting_samples::relation::weigh::moved]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.moved_loop.body
  (base : Slice field.K) («by» : Slice field.K) (x : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : Slice field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.K))
    (Slice field.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize base i
    let f ← Array.index_usize k 0#usize
    let k1 ← Slice.index_usize «by» i
    let f1 ← Array.index_usize k1 0#usize
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul x f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let (k2, index_mut_back) ← Slice.index_mut_usize out i
    let a ← Array.update k2 0#usize f3
    let s := index_mut_back a
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::weigh::moved]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.moved_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice field.K)
  (base : Slice field.K) («by» : Slice field.K) (x : moulin_core.field.Fp) :
  Result (Slice field.K)
  := do
  loop
    (fun (iter1, out1) => relation.weigh.moved_loop.body base «by» x iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::weigh::moved]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.moved
  (out : Slice field.K) (base : Slice field.K) («by» : Slice field.K)
  (x : moulin_core.field.Fp) :
  Result (Slice field.K)
  := do
  let i := Slice.len out
  relation.weigh.moved_loop { start := 0#usize, «end» := i } out base «by» x

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop0_loop0.body
  (g : Slice Std.I16) (rules : alloc.vec.Vec field.K) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I64 391#usize)
  (high : Array Std.I64 391#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    391#usize) × (Array Std.I64 391#usize)) ((Array Std.I64 391#usize) × (Array
    Std.I64 391#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let i ← relation.weigh.rule.TEST + j
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K) rules
        i
    let f ← Array.index_usize k c
    let x ← moulin_core.field.Fp.value f
    let i1 ← relation.values.TESTED
    let i2 ← j * i1
    let i3 ← j + 1#usize
    let i4 ← relation.values.TESTED
    let i5 ← i3 * i4
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) g { start := i2, «end» := i5 }
    let i6 ← lift (x &&& 4194303#u64)
    let i7 ← lift (UScalar.hcast .I32 i6)
    let low1 ← relation.weigh.add_row low i7 row
    let i8 ← x >>> 22#i32
    let i9 ← lift (UScalar.hcast .I32 i8)
    let high1 ← relation.weigh.add_row high i9 row
    ok (cont (iter1, low1, high1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16)
  (rules : alloc.vec.Vec field.K) (c : Std.Usize)
  (low : Array Std.I64 391#usize) (high : Array Std.I64 391#usize) :
  Result ((Array Std.I64 391#usize) × (Array Std.I64 391#usize))
  := do
  loop
    (fun (iter1, low1, high1) => relation.weigh.Weights.new_loop0_loop0.body g
      rules c iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop0_loop1.body
  (c : Std.Usize) (low : Array Std.I64 391#usize)
  (high : Array Std.I64 391#usize) (iter : core.ops.range.Range Std.Usize)
  (turned : alloc.vec.Vec field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.K)) (alloc.vec.Vec field.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some i =>
    let i1 ← Array.index_usize low i
    let i2 ← Array.index_usize high i
    let i3 ← i2 <<< 22#i32
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let f ← relation.values.residue i4
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K)
        turned i
    let a ← Array.update k c f
    let v := index_mut_back a
    ok (cont (iter1, v))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (turned : alloc.vec.Vec field.K)
  (c : Std.Usize) (low : Array Std.I64 391#usize)
  (high : Array Std.I64 391#usize) :
  Result (alloc.vec.Vec field.K)
  := do
  loop
    (fun (iter1, turned1) => relation.weigh.Weights.new_loop0_loop1.body c low
      high iter1 turned1)
    (iter, turned)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop0.body
  (g : Slice Std.I16) (rules : alloc.vec.Vec field.K)
  (iter : core.ops.range.Range Std.Usize) (turned : alloc.vec.Vec field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.K)) (alloc.vec.Vec field.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some c =>
    let low := Array.repeat 391#usize 0#i64
    let high := Array.repeat 391#usize 0#i64
    let (low1, high1) ←
      relation.weigh.Weights.new_loop0_loop0
        { start := 0#usize, «end» := relation.values.ROWS } g rules c low high
    let i ← relation.values.TESTED
    let turned1 ←
      relation.weigh.Weights.new_loop0_loop1 { start := 0#usize, «end» := i }
        turned c low1 high1
    ok (cont (iter1, turned1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16)
  (rules : alloc.vec.Vec field.K) (turned : alloc.vec.Vec field.K) :
  Result (alloc.vec.Vec field.K)
  := do
  loop
    (fun (iter1, turned1) => relation.weigh.Weights.new_loop0.body g rules
      iter1 turned1)
    (iter, turned)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop body 3:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop1.body
  (st : relation.Statement) (rules : alloc.vec.Vec field.K)
  (iter : core.ops.range.Range Std.Usize) (constant : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K)
    (relation.Statement × field.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (st, constant))
  | some j =>
    let i ← relation.weigh.rule.LINK + j
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K) rules
        i
    let f ← Array.index_usize st.link j
    let i1 ← glaze_proof.field.Fp.to_u64 f
    let f1 ← moulin_core.field.Fp.reduce i1
    let k1 ← field.K.scale k f1
    let constant1 ← field.K.Insts.CoreOpsArithSubKK.sub constant k1
    ok (cont (iter1, constant1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop 3:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop1
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (rules : alloc.vec.Vec field.K) (constant : field.K) :
  Result (relation.Statement × field.K)
  := do
  loop
    (fun (iter1, constant1) => relation.weigh.Weights.new_loop1.body st rules
      iter1 constant1)
    (iter, constant)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop body 4:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop2.body
  (z : Slice Std.I64) (rules : alloc.vec.Vec field.K)
  (iter : core.ops.range.Range Std.Usize) (constant : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K) field.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some j =>
    let i ← relation.weigh.rule.TEST + j
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K) rules
        i
    let i1 ← Slice.index_usize z j
    let k1 ← relation.weigh.times k i1
    let constant1 ← field.K.Insts.CoreOpsArithSubKK.sub constant k1
    ok (cont (iter1, constant1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop 4:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop2
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64)
  (rules : alloc.vec.Vec field.K) (constant : field.K) :
  Result field.K
  := do
  loop
    (fun (iter1, constant1) => relation.weigh.Weights.new_loop2.body z rules
      iter1 constant1)
    (iter, constant)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop body 5:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop3.body
  (st : relation.Statement) (rules : alloc.vec.Vec field.K)
  (iter : core.ops.range.Range Std.Usize)
  (tables : Array (Array field.K 32#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array field.K
    32#usize) 2#usize)) (relation.Statement × (Array (Array field.K 32#usize)
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (st, tables))
  | some j =>
    let i ← Array.index_usize st.shifts 0#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← j + i1
    let s ← i2 % 32#usize
    let k ←
      if s = 31#usize
      then
        do
        let k1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K)
            rules relation.weigh.rule.TOP
        field.K.Insts.CoreOpsArithNegK.neg k1
      else let s1 := alloc.vec.Vec.deref rules
           relation.weigh.ends s1 s
    let (a, index_mut_back) ← Array.index_mut_usize tables 0#usize
    let a1 ← Array.update a j k
    let s1 := alloc.vec.Vec.deref rules
    let i3 ← Array.index_usize st.shifts 1#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← j + i4
    let i6 ← i5 % 32#usize
    let i7 ← 31#usize + i6
    let k1 ← relation.weigh.ends s1 i7
    let tables1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize tables1 1#usize
    let a3 ← Array.update a2 j k1
    let a4 := index_mut_back1 a3
    ok (cont (iter1, a4))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]: loop 5:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.new_loop3
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (rules : alloc.vec.Vec field.K)
  (tables : Array (Array field.K 32#usize) 2#usize) :
  Result (relation.Statement × (Array (Array field.K 32#usize) 2#usize))
  := do
  loop
    (fun (iter1, tables1) => relation.weigh.Weights.new_loop3.body st rules
      iter1 tables1)
    (iter, tables)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::new]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Weights.new
  (st : relation.Statement) (chi : alloc.vec.Vec field.K) (g : Slice Std.I16)
  (z : Slice Std.I64) :
  Result relation.weigh.Weights
  := do
  let i := alloc.vec.Vec.len chi
  let i1 ← relation.weigh.rule.END
  let i2 ← i - i1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.K) chi { start := i2 }
  let rules ← alloc.slice.Slice.to_vec field.K.Insts.CoreCloneClone s
  let i3 := alloc.vec.Vec.len chi
  let i4 ← relation.weigh.rule.END
  let i5 ← i3 - i4
  let chi1 ← alloc.vec.Vec.truncate Global chi i5
  let i6 ← relation.values.TESTED
  let turned ← alloc.vec.from_elem field.K.Insts.CoreCloneClone field.K.ZERO i6
  let turned1 ←
    relation.weigh.Weights.new_loop0 { start := 0#usize, «end» := 5#usize } g
      rules turned
  let (st1, constant) ←
    relation.weigh.Weights.new_loop1 { start := 0#usize, «end» := 4#usize } st
      rules field.K.ZERO
  let constant1 ←
    relation.weigh.Weights.new_loop2
      { start := 0#usize, «end» := relation.values.ROWS } z rules constant
  let a := Array.repeat 32#usize field.K.ZERO
  let tables := Array.repeat 2#usize a
  let (st2, tables1) ←
    relation.weigh.Weights.new_loop3 { start := 0#usize, «end» := 32#usize }
      st1 rules tables
  let a1 ← Array.index_usize tables1 0#usize
  let a2 ← relation.weigh.on_products a1
  let a3 ← Array.index_usize tables1 1#usize
  let a4 ← relation.weigh.on_products a3
  let v ← relation.values.ranges st2.numbers
  ok
    {
      ranges := v,
      limbs := chi1,
      rules,
      turned := turned1,
      tables := (Array.make 2#usize [ a2, a4 ]),
      constant := constant1
    }

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::value]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.value_loop.body
  (k : Slice field.K) (i : Std.Usize) (v : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K) field.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← i + i1
    let k1 ← Slice.index_usize k i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i1
    let k2 ← relation.weigh.times k1 i3
    let out1 ← field.K.Insts.CoreOpsArithAddKK.add out k2
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::value]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.value_loop
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.K) (i : Std.Usize)
  (v : alloc.vec.Vec Std.I64) (out : field.K) :
  Result field.K
  := do
  loop
    (fun (iter1, out1) => relation.weigh.Weights.value_loop.body k i v iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::value]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Weights.value
  (self : relation.weigh.Weights) (r : Std.Usize) (k : Slice field.K)
  (d : field.K) :
  Result field.K
  := do
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      relation.values.Range) self.ranges r
  let r2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      relation.values.Range) self.ranges r
  let out ← relation.weigh.times d r2.least
  let i := alloc.vec.Vec.len r1.weights
  relation.weigh.Weights.value_loop { start := 0#usize, «end» := i } k 
    r1.first r1.weights out

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::lookups]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.lookups_loop.body
  (self : relation.weigh.Weights) (d : field.K) (b : Slice field.K)
  (pairs : zeroize.Zeroizing (Array (Array field.K 4#usize) 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (Array (Array field.K 8#usize) 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array field.K 8#usize) 4#usize))) (zeroize.Zeroizing (Array (Array
    field.K 8#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some h =>
    let k ← Slice.index_usize b 2#usize
    let k1 ← relation.weigh.pick h 0#usize k d
    let k2 ← Slice.index_usize b 3#usize
    let k3 ← relation.weigh.pick h 1#usize k2 d
    let k4 ← relation.weigh.mul k1 k3
    let k5 ← Slice.index_usize b 4#usize
    let k6 ← relation.weigh.pick h 2#usize k5 d
    let k7 ← relation.weigh.mul k4 k6
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 8#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) parts
    let (a1, index_mut_back) ← Array.index_mut_usize a 0#usize
    let a2 ← Array.update a1 h k7
    let a3 ← Array.index_usize self.tables 0#usize
    let i ← 4#usize * h
    let i1 ← 4#usize * h
    let i2 ← i1 + 4#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice field.K)) a3
        { start := i, «end» := i2 }
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) pairs
    let a5 ← Array.index_usize a4 0#usize
    let s1 ← lift (Array.to_slice a5)
    let k8 ← relation.weigh.dot s s1
    let a6 := index_mut_back a2
    let parts1 := deref_mut_back a6
    let (a7, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 8#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) parts1
    let (a8, index_mut_back1) ← Array.index_mut_usize a7 1#usize
    let a9 ← Array.update a8 h k8
    let a10 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) pairs
    let i3 ← h % 4#usize
    let a11 ← Array.index_usize a10 2#usize
    let k9 ← Array.index_usize a11 i3
    let k10 ← Slice.index_usize b 9#usize
    let k11 ← relation.weigh.pick h 2#usize k10 d
    let k12 ← relation.weigh.mul k9 k11
    let a12 := index_mut_back1 a9
    let parts2 := deref_mut_back1 a12
    let (a13, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 8#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) parts2
    let (a14, index_mut_back2) ← Array.index_mut_usize a13 2#usize
    let a15 ← Array.update a14 h k12
    let a16 ← Array.index_usize self.tables 1#usize
    let i4 ← 4#usize * h
    let i5 ← 4#usize * h
    let i6 ← i5 + 4#usize
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice field.K)) a16
        { start := i4, «end» := i6 }
    let a17 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) pairs
    let a18 ← Array.index_usize a17 1#usize
    let s3 ← lift (Array.to_slice a18)
    let k13 ← relation.weigh.dot s2 s3
    let a19 := index_mut_back2 a15
    let parts3 := deref_mut_back2 a19
    let (a20, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 8#usize
        (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))) parts3
    let (a21, index_mut_back3) ← Array.index_mut_usize a20 3#usize
    let a22 ← Array.update a21 h k13
    let a23 := index_mut_back3 a22
    let z := deref_mut_back3 a23
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::lookups]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.lookups_loop
  (iter : core.ops.range.Range Std.Usize) (self : relation.weigh.Weights)
  (d : field.K) (b : Slice field.K)
  (pairs : zeroize.Zeroizing (Array (Array field.K 4#usize) 3#usize))
  (parts : zeroize.Zeroizing (Array (Array field.K 8#usize) 4#usize)) :
  Result (zeroize.Zeroizing (Array (Array field.K 8#usize) 4#usize))
  := do
  loop
    (fun (iter1, parts1) => relation.weigh.Weights.lookups_loop.body self d b
      pairs iter1 parts1)
    (iter, parts)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::lookups]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Weights.lookups
  (self : relation.weigh.Weights) (k : Slice field.K) (d : field.K) :
  Result field.K
  := do
  let b ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) k
      { start := relation.values.at.BITS, «end» := relation.values.at.E }
  let p ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) k
      { start := relation.values.at.JOINS, «end» := relation.values.at.RADIUS }
  let k1 ← Slice.index_usize b 0#usize
  let k2 ← Slice.index_usize b 1#usize
  let k3 ← Slice.index_usize p 0#usize
  let k4 ← Slice.index_usize b 5#usize
  let k5 ← Slice.index_usize b 6#usize
  let k6 ← Slice.index_usize p 1#usize
  let k7 ← Slice.index_usize b 7#usize
  let k8 ← Slice.index_usize b 8#usize
  let k9 ← Slice.index_usize p 2#usize
  let pairs ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)))
      (Array.make 3#usize [
        Array.make 4#usize [ d, k1, k2, k3 ],
        Array.make 4#usize [ d, k4, k5, k6 ],
        Array.make 4#usize [ d, k7, k8, k9 ]
        ])
  let a := Array.repeat 8#usize field.K.ZERO
  let a1 := Array.repeat 4#usize a
  let parts ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) a1
  let parts1 ←
    relation.weigh.Weights.lookups_loop { start := 0#usize, «end» := 8#usize }
      self d b pairs parts
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) parts1
  let a3 ← Array.index_usize a2 0#usize
  let s ← lift (Array.to_slice a3)
  let a4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) parts1
  let a5 ← Array.index_usize a4 1#usize
  let s1 ← lift (Array.to_slice a5)
  let k10 ← relation.weigh.dot s s1
  let k11 ← Slice.index_usize k relation.values.at.TOP
  let a6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) parts1
  let a7 ← Array.index_usize a6 2#usize
  let s2 ← lift (Array.to_slice a7)
  let a8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) parts1
  let a9 ← Array.index_usize a8 3#usize
  let s3 ← lift (Array.to_slice a9)
  let k12 ← relation.weigh.dot s2 s3
  let k13 ← relation.weigh.mul k11 k12
  field.K.Insts.CoreOpsArithAddKK.add k10 k13

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop0.body
  (k : Slice field.K) (three : field.K) (two : field.K)
  (iter : core.ops.range.Range Std.Usize)
  (terms : zeroize.Zeroizing (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.K))) (zeroize.Zeroizing (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let i1 ← relation.values.at.LIMBS + i
    let k1 ← Slice.index_usize k i1
    let i2 ← relation.values.at.LIMBS + i
    let k2 ← Slice.index_usize k i2
    let k3 ← field.K.Insts.CoreOpsArithSubKK.sub k2 three
    let t ← relation.weigh.mul k1 k3
    let k4 ← field.K.Insts.CoreOpsArithAddKK.add t two
    let k5 ← relation.weigh.mul t k4
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) terms
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K) v
        i
    let v1 := index_mut_back k5
    let terms1 := deref_mut_back v1
    ok (cont (iter1, terms1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.K)
  (terms : zeroize.Zeroizing (alloc.vec.Vec field.K)) (three : field.K)
  (two : field.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, terms1) => relation.weigh.Weights.weigh_loop0.body k three two
      iter1 terms1)
    (iter, terms)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop1.body
  (k : Slice field.K) (d : field.K) (iter : core.ops.range.Range Std.Usize)
  (second : zeroize.Zeroizing (Array field.K 23#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array field.K 23#usize))) (zeroize.Zeroizing (Array field.K 23#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done second)
  | some i =>
    let bit ←
      if i < relation.weigh.rule.BETA
      then do
           let i1 ← relation.values.at.BITS + i
           Slice.index_usize k i1
      else Slice.index_usize k relation.values.at.BETA
    let k1 ← field.K.Insts.CoreOpsArithSubKK.sub bit d
    let k2 ← relation.weigh.mul bit k1
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) second
    let a1 ← Array.update a i k2
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.K) (d : field.K)
  (second : zeroize.Zeroizing (Array field.K 23#usize)) :
  Result (zeroize.Zeroizing (Array field.K 23#usize))
  := do
  loop
    (fun (iter1, second1) => relation.weigh.Weights.weigh_loop1.body k d iter1
      second1)
    (iter, second)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop2.body
  (k : Slice field.K) (d : field.K) (iter : core.ops.range.Range Std.Usize)
  (second : zeroize.Zeroizing (Array field.K 23#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array field.K 23#usize))) (zeroize.Zeroizing (Array field.K 23#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done second)
  | some p =>
    let i ←
      Array.index_usize (Array.make 3#usize [ 0#usize, 5#usize, 7#usize ]) p
    let b ← relation.values.at.BITS + i
    let i1 ← relation.values.at.JOINS + p
    let k1 ← Slice.index_usize k i1
    let k2 ← relation.weigh.mul k1 d
    let k3 ← Slice.index_usize k b
    let i2 ← b + 1#usize
    let k4 ← Slice.index_usize k i2
    let k5 ← relation.weigh.mul k3 k4
    let k6 ← field.K.Insts.CoreOpsArithSubKK.sub k2 k5
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) second
    let i3 ← relation.weigh.rule.JOINS + p
    let a1 ← Array.update a i3 k6
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop2
  (iter : core.ops.range.Range Std.Usize) (k : Slice field.K) (d : field.K)
  (second : zeroize.Zeroizing (Array field.K 23#usize)) :
  Result (zeroize.Zeroizing (Array field.K 23#usize))
  := do
  loop
    (fun (iter1, second1) => relation.weigh.Weights.weigh_loop2.body k d iter1
      second1)
    (iter, second)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop body 3:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop3.body
  (a : Array glaze_proof.field.Fp 4#usize) (k : Slice field.K)
  (chi : alloc.vec.Vec field.K) (iter : core.ops.range.Range Std.Usize)
  (first : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K) field.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    let f ← Array.index_usize a j
    let i ← glaze_proof.field.Fp.to_u64 f
    let lambda ← moulin_core.field.Fp.reduce i
    let i1 ← relation.weigh.rule.LINK + j
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K) chi
        i1
    let i2 ← relation.values.at.MU + j
    let k2 ← Slice.index_usize k i2
    let k3 ← Slice.index_usize k relation.values.at.E
    let k4 ← field.K.scale k3 lambda
    let k5 ← field.K.Insts.CoreOpsArithAddKK.add k2 k4
    let k6 ← relation.weigh.mul k1 k5
    let first1 ← field.K.Insts.CoreOpsArithAddKK.add first k6
    ok (cont (iter1, first1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]: loop 3:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh_loop3
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize) (k : Slice field.K)
  (chi : alloc.vec.Vec field.K) (first : field.K) :
  Result field.K
  := do
  loop
    (fun (iter1, first1) => relation.weigh.Weights.weigh_loop3.body a k chi
      iter1 first1)
    (iter, first)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::weigh]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Weights.weigh
  (self : relation.weigh.Weights) (st : relation.Statement) (k : Slice field.K)
  (maps : Slice field.K) (d : field.K) :
  Result field.K
  := do
  let d2 ← relation.weigh.mul d d
  let g ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) k
      { start := relation.values.at.ROOTS, «end» := relation.values.at.TOP }
  let i := alloc.vec.Vec.len self.limbs
  let v ← alloc.vec.from_elem field.K.Insts.CoreCloneClone field.K.ZERO i
  let terms ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) v
  let three ← relation.weigh.times d 3#i64
  let two ← field.K.Insts.CoreOpsArithAddKK.add d2 d2
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) terms
  let i1 := alloc.vec.Vec.len v1
  let terms1 ←
    relation.weigh.Weights.weigh_loop0 { start := 0#usize, «end» := i1 } k
      terms three two
  let s := alloc.vec.Vec.deref self.limbs
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) terms1
  let s1 := alloc.vec.Vec.deref v2
  let k1 ← relation.weigh.dot s s1
  let k2 ← relation.weigh.Weights.lookups self k d
  let four ← field.K.Insts.CoreOpsArithAddKK.add k1 k2
  let a := Array.repeat 23#usize field.K.ZERO
  let second ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 23#usize
      (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) a
  let second1 ←
    relation.weigh.Weights.weigh_loop1
      { start := relation.weigh.rule.BITS, «end» := relation.weigh.rule.SIGN }
      k d second
  let k3 ← Slice.index_usize k relation.values.at.SIGN
  let k4 ← Slice.index_usize k relation.values.at.SIGN
  let k5 ← relation.weigh.mul k3 k4
  let k6 ← field.K.Insts.CoreOpsArithSubKK.sub k5 d2
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second1
  let a2 ← Array.update a1 relation.weigh.rule.SIGN k6
  let z := deref_mut_back a2
  let second2 ←
    relation.weigh.Weights.weigh_loop2 { start := 0#usize, «end» := 3#usize } k
      d z
  let r ← Slice.index_usize k relation.values.at.RADIUS
  let a3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.K) k { «end» := relation.values.at.KAPPA }
  let kappa ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) k
      { start := relation.values.at.KAPPA, «end» := relation.values.at.BITS }
  let k7 ← Slice.index_usize k relation.values.at.TOP
  let k8 ← relation.weigh.mul k7 d
  let (a4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second2
  let a5 ← Array.update a4 relation.weigh.rule.TOP k8
  let k9 ← relation.weigh.Weights.value self relation.values.range.LOW k d
  let k10 ← field.K.Insts.CoreOpsArithSubKK.sub r k9
  let k11 ← relation.weigh.mul k10 d
  let second3 := deref_mut_back1 a5
  let (a6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second3
  let a7 ← Array.update a6 relation.weigh.rule.LOW k11
  let k12 ← relation.weigh.Weights.value self relation.values.range.HIGH k d
  let k13 ← field.K.Insts.CoreOpsArithAddKK.add r k12
  let k14 ← relation.weigh.mul k13 d
  let k15 ← field.K.Insts.CoreOpsArithNegK.neg k14
  let k16 ← Slice.index_usize g 5#usize
  let k17 ← Slice.index_usize g 5#usize
  let k18 ← relation.weigh.mul k16 k17
  let k19 ← field.K.Insts.CoreOpsArithSubKK.sub k15 k18
  let second4 := deref_mut_back2 a7
  let (a8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second4
  let a9 ← Array.update a8 relation.weigh.rule.HIGH k19
  let k20 ← relation.weigh.dot a3 a3
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.K) g { «end» := 2#usize }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.K) g { «end» := 2#usize }
  let k21 ← relation.weigh.dot s2 s3
  let k22 ← field.K.Insts.CoreOpsArithAddKK.add k20 k21
  let k23 ← relation.weigh.Weights.value self relation.values.range.GAP k d
  let i2 ← relation.values.NORM * relation.values.NORM
  let k24 ← relation.weigh.times d i2
  let k25 ← field.K.Insts.CoreOpsArithSubKK.sub k23 k24
  let k26 ← relation.weigh.mul k25 d
  let k27 ← field.K.Insts.CoreOpsArithAddKK.add k22 k26
  let second5 := deref_mut_back3 a9
  let (a10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second5
  let a11 ← Array.update a10 relation.weigh.rule.NORM k27
  let squares ← relation.weigh.dot kappa kappa
  let i3 ← st.numbers.b * st.numbers.b
  let i4 ← i3 / st.numbers.tau
  let top ← relation.weigh.times d i4
  let k28 ← relation.weigh.Weights.value self relation.values.range.KAPPA k d
  let k29 ← field.K.Insts.CoreOpsArithSubKK.sub top k28
  let k30 ← relation.weigh.mul k29 d
  let k31 ← field.K.Insts.CoreOpsArithSubKK.sub k30 squares
  let k32 ← field.K.Insts.CoreOpsArithSubKK.sub k31 squares
  let k33 ← Slice.index_usize kappa 0#usize
  let k34 ← Slice.index_usize kappa 0#usize
  let k35 ← relation.weigh.mul k33 k34
  let t ← field.K.Insts.CoreOpsArithAddKK.add k32 k35
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) g { start := 2#usize, «end» := 5#usize }
  let s5 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) g { start := 2#usize, «end» := 5#usize }
  let k36 ← relation.weigh.dot s4 s5
  let t1 ← field.K.Insts.CoreOpsArithSubKK.sub t k36
  let k37 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K)
      self.rules relation.weigh.rule.KAPPA
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      relation.values.Range) self.ranges relation.values.range.KAPPA
  let k38 ← relation.weigh.times d2 r1.free
  let k39 ← field.K.Insts.CoreOpsArithSubKK.sub t1 k38
  let k40 ← relation.weigh.mul t1 k39
  let k41 ← relation.weigh.mul k37 k40
  let four1 ← field.K.Insts.CoreOpsArithAddKK.add four k41
  let u ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.K) maps { «end» := 256#usize }
  let i5 ← 256#usize + relation.values.DIM
  let one ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) maps { start := 256#usize, «end» := i5 }
  let i6 ← 256#usize + relation.values.DIM
  let other ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.K) maps
      { start := i6 }
  let x ← relation.weigh.Weights.value self relation.values.range.X1 k d
  let k42 ← relation.weigh.Weights.value self relation.values.range.OTHER k d
  let k43 ← field.K.Insts.CoreOpsArithAddKK.add x k42
  let k44 ← Slice.index_usize k relation.values.at.BETA
  let pad ← field.K.Insts.CoreOpsArithAddKK.add k43 k44
  let k45 ← relation.weigh.dot u u
  let k46 ← relation.weigh.mul pad pad
  let k47 ← field.K.Insts.CoreOpsArithAddKK.add k45 k46
  let k48 ← field.K.Insts.CoreOpsArithAddKK.add x x
  let k49 ← Slice.index_usize k relation.values.at.BETA
  let k50 ← field.K.Insts.CoreOpsArithAddKK.add k48 k49
  let i7 ← st.numbers.b * st.numbers.b
  let k51 ← relation.weigh.times d i7
  let k52 ← field.K.Insts.CoreOpsArithSubKK.sub k50 k51
  let k53 ← relation.weigh.mul k52 d
  let k54 ← field.K.Insts.CoreOpsArithAddKK.add k47 k53
  let second6 := deref_mut_back4 a11
  let (a12, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second6
  let a13 ← Array.update a12 relation.weigh.rule.PAD k54
  let na ← relation.weigh.Weights.value self relation.values.range.NA k d
  let ea ← relation.weigh.Weights.value self relation.values.range.EA k d
  let nb ← relation.weigh.Weights.value self relation.values.range.NB k d
  let n0 ← relation.weigh.Weights.value self relation.values.range.N0 k d
  let k55 ← relation.weigh.dot u one
  let k56 ← Slice.index_usize one 256#usize
  let k57 ← relation.weigh.mul pad k56
  let k58 ← field.K.Insts.CoreOpsArithAddKK.add k55 k57
  let i8 ← 1#i64 <<< 16#i32
  let k59 ← relation.weigh.times na i8
  let k60 ← field.K.Insts.CoreOpsArithAddKK.add k59 ea
  let k61 ← relation.weigh.mul k60 d
  let k62 ← field.K.Insts.CoreOpsArithSubKK.sub k58 k61
  let second7 := deref_mut_back5 a13
  let (a14, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second7
  let a15 ← Array.update a14 relation.weigh.rule.FIRST k62
  let k63 ← relation.weigh.dot u other
  let k64 ← Slice.index_usize other 256#usize
  let k65 ← relation.weigh.mul pad k64
  let k66 ← field.K.Insts.CoreOpsArithAddKK.add k63 k65
  let i9 ← 1#i64 <<< 20#i32
  let k67 ← relation.weigh.times nb i9
  let k68 ← field.K.Insts.CoreOpsArithAddKK.add k67 n0
  let k69 ← relation.weigh.times ea 16#i64
  let k70 ← field.K.Insts.CoreOpsArithSubKK.sub k68 k69
  let k71 ← relation.weigh.mul k70 d
  let k72 ← field.K.Insts.CoreOpsArithSubKK.sub k66 k71
  let second8 := deref_mut_back6 a15
  let (a16, deref_mut_back7) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 23#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes)) second8
  let a17 ← Array.update a16 relation.weigh.rule.SECOND k72
  let i10 ← glaze_proof.field.Fp.to_u64 st.score
  let f ← moulin_core.field.Fp.reduce i10
  let f1 ← moulin_core.field.Fp.from_i64 st.numbers.constant
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
  let sent ← field.K.scale d f2
  let k73 ← field.K.Insts.CoreOpsArithAddKK.add na nb
  let k74 ← relation.weigh.times k73 st.numbers.m0
  let k75 ← relation.weigh.times r st.numbers.m1
  let k76 ← field.K.Insts.CoreOpsArithAddKK.add k74 k75
  let t2 ← relation.weigh.mul r k76
  let k77 ← Slice.index_usize k relation.values.at.E
  let k78 ← field.K.Insts.CoreOpsArithSubKK.sub sent k77
  let k79 ← relation.weigh.Weights.value self relation.values.range.SLACK k d
  let k80 ← field.K.Insts.CoreOpsArithSubKK.sub k78 k79
  let k81 ← relation.weigh.mul k80 d
  let t3 ← field.K.Insts.CoreOpsArithAddKK.add t2 k81
  let k82 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.K)
      self.rules relation.weigh.rule.SCORE
  let r2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      relation.values.Range) self.ranges relation.values.range.SLACK
  let k83 ← relation.weigh.times d2 r2.free
  let k84 ← field.K.Insts.CoreOpsArithSubKK.sub t3 k83
  let k85 ← relation.weigh.mul t3 k84
  let k86 ← relation.weigh.mul k82 k85
  let four2 ← field.K.Insts.CoreOpsArithAddKK.add four1 k86
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.K) self.rules { start := relation.weigh.rule.TEST }
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.K) k
      { start := relation.values.at.Y, «end» := relation.values.at.SIGN }
  let k87 ← relation.weigh.dot s6 s7
  let k88 ← relation.weigh.mul self.constant d
  let first ← field.K.Insts.CoreOpsArithAddKK.add k87 k88
  let first1 ←
    relation.weigh.Weights.weigh_loop3 { start := 0#usize, «end» := 4#usize }
      st.lambda k self.rules first
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.K) k { «end» := relation.values.at.BITS }
  let s9 := alloc.vec.Vec.deref self.turned
  let k89 ← relation.weigh.dot s8 s9
  let s10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.K) self.turned { start := relation.values.at.BITS }
  let k90 ← relation.weigh.dot g s10
  let turned ← field.K.Insts.CoreOpsArithAddKK.add k89 k90
  let second9 := deref_mut_back7 a17
  let a18 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      23#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      second9
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice field.K)) a18 ()
  let s12 := alloc.vec.Vec.deref self.rules
  let k91 ← relation.weigh.dot s11 s12
  let k92 ← Slice.index_usize k relation.values.at.SIGN
  let k93 ← relation.weigh.mul k92 turned
  let k94 ← field.K.Insts.CoreOpsArithAddKK.add k91 k93
  let k95 ← relation.weigh.mul first1 d
  let all ← field.K.Insts.CoreOpsArithAddKK.add k94 k95
  let k96 ← relation.weigh.mul all d2
  field.K.Insts.CoreOpsArithAddKK.add four2 k96

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::prove]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.Weights.prove_loop.body
  (self : relation.weigh.Weights) (st : relation.Statement) (w : Slice field.K)
  (tags : Slice field.K)
  (s : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (iter : core.ops.range.Range Std.Usize) (images : relation.weigh.Maps)
  (y : zeroize.Zeroizing (Array field.K 4#usize))
  (k : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (maps : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relation.weigh.Maps ×
    (zeroize.Zeroizing (Array field.K 4#usize)) × (moulin_core.secret.Secret
    (alloc.vec.Vec field.K)) × (moulin_core.secret.Secret (alloc.vec.Vec
    field.K))) (zeroize.Zeroizing (Array field.K 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some p =>
    let i ←
      Array.index_usize (Array.make 4#usize [ 0#i64, 1#i64, (-1)#i64, 2#i64 ])
        p
    let x ← moulin_core.field.Fp.from_i64 i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) k
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← relation.weigh.moved s1 tags w x
    let (v1, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) maps
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) s
    let s4 := alloc.vec.Vec.deref v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) images
    let s5 := alloc.vec.Vec.deref v3
    let s6 ← relation.weigh.moved s3 s4 s5 x
    let v4 := deref_mut_back1 s2
    let k1 := deref_mut_back v4
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) k1
    let s7 := alloc.vec.Vec.deref v5
    let v6 := deref_mut_back3 s6
    let maps1 := deref_mut_back2 v6
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) maps1
    let s8 := alloc.vec.Vec.deref v7
    let k2 ← field.K.of x
    let k3 ← relation.weigh.Weights.weigh self st s7 s8 k2
    let (a, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) y
    let a1 ← Array.update a p k3
    let z := deref_mut_back4 a1
    ok (cont (iter1, images, z, k1, maps1))

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::prove]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.Weights.prove_loop
  (iter : core.ops.range.Range Std.Usize) (self : relation.weigh.Weights)
  (st : relation.Statement) (w : Slice field.K) (images : relation.weigh.Maps)
  (tags : Slice field.K)
  (s : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (y : zeroize.Zeroizing (Array field.K 4#usize))
  (k : moulin_core.secret.Secret (alloc.vec.Vec field.K))
  (maps : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (zeroize.Zeroizing (Array field.K 4#usize))
  := do
  loop
    (fun (iter1, images1, y1, k1, maps1) =>
      relation.weigh.Weights.prove_loop.body self st w tags s iter1 images1 y1
      k1 maps1)
    (iter, images, y, k, maps)

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::prove]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Weights.prove
  (self : relation.weigh.Weights) (st : relation.Statement)
  (split : Array (alloc.vec.Vec Std.I16) 2#usize) (w : Slice field.K)
  (images : relation.weigh.Maps) (tags : Slice field.K)
  (masks : Array (Array field.K 3#usize) 2#usize) :
  Result (zeroize.Zeroizing (Array field.K 4#usize))
  := do
  let base ← relation.weigh.Maps.new st split tags 5#usize
  let a := Array.repeat 4#usize field.K.ZERO
  let y ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) a
  let v ← alloc.slice.Slice.to_vec field.K.Insts.CoreCloneClone tags
  let k ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) base
  let s := alloc.vec.Vec.deref v1
  let v2 ← alloc.slice.Slice.to_vec field.K.Insts.CoreCloneClone s
  let maps ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) v2
  let y1 ←
    relation.weigh.Weights.prove_loop { start := 0#usize, «end» := 4#usize }
      self st w images tags base y k maps
  let f ← moulin_core.field.Fp.from_i64 2#i64
  let half ← moulin_core.field.Fp.inv f
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k1 ← Array.index_usize a1 1#usize
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k2 ← Array.index_usize a2 2#usize
  let k3 ← field.K.Insts.CoreOpsArithAddKK.add k1 k2
  let k4 ← field.K.scale k3 half
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k5 ← Array.index_usize a3 0#usize
  let even ← field.K.Insts.CoreOpsArithSubKK.sub k4 k5
  let a4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k6 ← Array.index_usize a4 1#usize
  let a5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k7 ← Array.index_usize a5 2#usize
  let k8 ← field.K.Insts.CoreOpsArithSubKK.sub k6 k7
  let odd ← field.K.scale k8 half
  let a6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k9 ← Array.index_usize a6 3#usize
  let a7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k10 ← Array.index_usize a7 0#usize
  let k11 ← field.K.Insts.CoreOpsArithSubKK.sub k9 k10
  let k12 ← relation.weigh.times even 4#i64
  let k13 ← field.K.Insts.CoreOpsArithSubKK.sub k11 k12
  let k14 ← field.K.Insts.CoreOpsArithSubKK.sub k13 odd
  let k15 ← field.K.Insts.CoreOpsArithSubKK.sub k14 odd
  let f1 ← moulin_core.field.Fp.from_i64 6#i64
  let f2 ← moulin_core.field.Fp.inv f1
  let third ← field.K.scale k15 f2
  let m ← Array.index_usize masks 0#usize
  let mu ← Array.index_usize masks 1#usize
  let a8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      y1
  let k16 ← Array.index_usize a8 0#usize
  let k17 ← Array.index_usize m 0#usize
  let k18 ← field.K.Insts.CoreOpsArithAddKK.add k16 k17
  let k19 ← field.K.Insts.CoreOpsArithSubKK.sub odd third
  let k20 ← Array.index_usize m 1#usize
  let k21 ← field.K.Insts.CoreOpsArithAddKK.add k19 k20
  let k22 ← Array.index_usize mu 0#usize
  let k23 ← field.K.Insts.CoreOpsArithAddKK.add k21 k22
  let k24 ← Array.index_usize m 2#usize
  let k25 ← field.K.Insts.CoreOpsArithAddKK.add even k24
  let k26 ← Array.index_usize mu 1#usize
  let k27 ← field.K.Insts.CoreOpsArithAddKK.add k25 k26
  let k28 ← Array.index_usize mu 2#usize
  let k29 ← field.K.Insts.CoreOpsArithAddKK.add third k28
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
    (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
    (Array.make 4#usize [ k18, k23, k27, k29 ])

/-- [glaze_lasting_samples::relation::weigh::{glaze_lasting_samples::relation::weigh::Weights}::solve]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.Weights.solve
  (self : relation.weigh.Weights) (st : relation.Statement)
  (split : Array (alloc.vec.Vec Std.I16) 2#usize) (keys : Slice field.K)
  (d : field.K) (masks : Array field.K 3#usize) (sent : Slice field.K) :
  Result field.K
  := do
  let maps ← relation.weigh.Maps.new st split keys 5#usize
  let k ← Array.index_usize masks 2#usize
  let k1 ← Slice.index_usize sent 1#usize
  let k2 ← field.K.Insts.CoreOpsArithSubKK.sub k k1
  let k3 ← Slice.index_usize sent 2#usize
  let k4 ← relation.weigh.mul k3 d
  let k5 ← field.K.Insts.CoreOpsArithSubKK.sub k2 k4
  let k6 ← relation.weigh.mul k5 d
  let k7 ← Array.index_usize masks 1#usize
  let k8 ← field.K.Insts.CoreOpsArithAddKK.add k6 k7
  let k9 ← Slice.index_usize sent 0#usize
  let k10 ← field.K.Insts.CoreOpsArithSubKK.sub k8 k9
  let rest ← relation.weigh.mul k10 d
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) maps
  let s := alloc.vec.Vec.deref v
  let k11 ← relation.weigh.Weights.weigh self st keys s d
  let k12 ← Array.index_usize masks 0#usize
  let k13 ← field.K.Insts.CoreOpsArithAddKK.add k11 k12
  field.K.Insts.CoreOpsArithAddKK.add k13 rest

/-- [glaze_lasting_samples::relation::weigh::mask_values]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.mask_values_loop.body
  (values : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array field.K 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array field.K 3#usize))) (zeroize.Zeroizing (Array field.K 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let f ← Slice.index_usize values x
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← x / 5#usize
    let i1 ← x % 5#usize
    let (k, index_mut_back) ← Array.index_mut_usize a i
    let a1 ← Array.update k i1 f
    let a2 := index_mut_back a1
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::weigh::mask_values]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.mask_values_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (out : zeroize.Zeroizing (Array field.K 3#usize)) :
  Result (zeroize.Zeroizing (Array field.K 3#usize))
  := do
  loop
    (fun (iter1, out1) => relation.weigh.mask_values_loop.body values iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::weigh::mask_values]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.mask_values
  (values : Slice moulin_core.field.Fp) :
  Result (zeroize.Zeroizing (Array field.K 3#usize))
  := do
  let a := Array.repeat 3#usize field.K.ZERO
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) a
  relation.weigh.mask_values_loop { start := 0#usize, «end» := 15#usize }
    values out

/-- [glaze_lasting_samples::relation::weigh::mask_keys]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.weigh.mask_keys_loop.body
  (keys : Slice field.K) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array field.K 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array field.K 3#usize))) (zeroize.Zeroizing (Array field.K 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← x % 5#usize
    let a := field.K.ZERO
    let a1 ← Array.update a i moulin_core.field.Fp.ONE
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← x / 5#usize
    let k ← Array.index_usize a2 i1
    let k1 ← Slice.index_usize keys x
    let k2 ← relation.weigh.mul k1 a1
    let k3 ← field.K.Insts.CoreOpsArithAddKK.add k k2
    let (a3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        field.K.Insts.ZeroizeDefaultIsZeroes)) out
    let i2 ← x / 5#usize
    let a4 ← Array.update a3 i2 k3
    let z := deref_mut_back a4
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::weigh::mask_keys]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.weigh.mask_keys_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice field.K)
  (out : zeroize.Zeroizing (Array field.K 3#usize)) :
  Result (zeroize.Zeroizing (Array field.K 3#usize))
  := do
  loop
    (fun (iter1, out1) => relation.weigh.mask_keys_loop.body keys iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::weigh::mask_keys]:
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
def _root_.glaze_lasting_samples.relation.weigh.mask_keys
  (keys : Slice field.K) :
  Result (zeroize.Zeroizing (Array field.K 3#usize))
  := do
  let a := Array.repeat 3#usize field.K.ZERO
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) a
  relation.weigh.mask_keys_loop { start := 0#usize, «end» := 15#usize } keys
    out

end glaze_lasting_samples
