-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.Pingo.Models
import Rust.PingoBound.Funs.RelationSealed
import Rust.PingoKeys.Models
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::relation::late::RADII]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible] def _root_.pingo.relation.late.RADII : Std.Usize := params.LEAF

/-- [pingo::relation::late::LEAF]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.LEAF : Result Std.Usize :=
  relation.late.RADII + params.SHELLS

/-- [pingo::relation::late::sizes]: loop body 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.sizes_loop.body
  (out : Array Std.U8 327#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 327#usize) × Std.Usize) (Array Std.U8
    327#usize))
  := do
  let i1 ← params.ENTRIES
  if i < i1
  then
    let a ← params.SIZES
    let i2 ← Array.index_usize a i
    let i3 ← if i < relation.late.RADII
             then ok i
             else i + params.SHELLS
    let a1 ← Array.update out i3 i2
    let i4 ← i + 1#usize
    ok (cont (a1, i4))
  else ok (done out)

/-- [pingo::relation::late::sizes]: loop 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.sizes_loop
  (out : Array Std.U8 327#usize) (i : Std.Usize) :
  Result (Array Std.U8 327#usize)
  := do
  loop
    (fun (out1, i1) => relation.late.sizes_loop.body out1 i1)
    (out, i)

/-- [pingo::relation::late::sizes]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.sizes : Result (Array Std.U8 327#usize) := do
  let out := Array.repeat 327#usize 10#u8
  let out1 ← relation.late.sizes_loop out 0#usize
  let out2 ← Array.update out1 relation.late.RADII 14#u8
  let i ← relation.late.LEAF
  let i1 ← i - 1#usize
  Array.update out2 i1 13#u8

/-- [pingo::relation::late::SIZES]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.SIZES : Result (Array Std.U8 327#usize) :=
  relation.late.sizes

/-- [pingo::relation::late::ENTRIES]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.ENTRIES : Result Std.Usize := do
  let i ← relation.late.LEAF
  i + params.LATER

/-- [pingo::relation::late::EQUATIONS]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.EQUATIONS : Result Std.Usize := relation.EQUATIONS + 1#usize

/-- [pingo::relation::late::PICK]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.PICK : Std.Usize := relation.EQUATIONS

/-- [pingo::relation::late::SHELL_PLACE]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.SHELL_PLACE : Std.Usize := 405#usize

/-- [pingo::relation::late::RANK_PLACE]
    Source: 'glaze/shared/src/relation/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.relation.late.RANK_PLACE : Std.Usize := 434#usize

/-- [pingo::relation::late::centre]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.centre (i : Std.Usize) : Result Std.I128 := do
  if i < relation.late.RADII
  then params.centre i
  else
    if i = relation.late.RADII
    then
      let i1 ← 1#i128 <<< 15#i32
      let i2 ← Array.index_usize params.ENDS 0#usize
      let i3 ← lift (IScalar.cast .I128 i2)
      let i4 ← i1 + i3
      i4 / 2#i128
    else
      let i1 ← relation.late.LEAF
      if i < i1
      then
        let i2 ← i - relation.late.RADII
        let i3 ← i2 - 1#usize
        let i4 ← Array.index_usize params.ENDS i3
        let i5 ← i4 - 1#i64
        let i6 ← i - relation.late.RADII
        let i7 ← Array.index_usize params.ENDS i6
        let i8 ← i5 + i7
        let i9 ← lift (IScalar.cast .I128 i8)
        i9 / 2#i128
      else let i2 ← i - params.SHELLS
           params.centre i2

/-- [pingo::relation::late::least]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.least (l : Std.Usize) : Result Std.U64 := do
  let i ← l + 1#usize
  if i < params.SHELLS
  then let a ← params.TAILS
       let i1 ← l + 1#usize
       Array.index_usize a i1
  else ok 0#u64

/-- [pingo::relation::late::entries]: loop body 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.entries_loop0.body
  (i : Std.Usize) (radii : Array Std.I64 16#usize)
  (iter : core.ops.range.Range Std.Usize)
  (ends : zeroize.Zeroizing (Array Std.I64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 3#usize))) (zeroize.Zeroizing (Array Std.I64 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ends)
  | some l =>
    let i1 ← lift (i ^^^ l)
    let other ← lift (UScalar.hcast .I64 i1)
    let i2 ← core.num.I64.wrapping_neg other
    let i3 ← lift (other ||| i2)
    let i4 ← i3 >>> 63#i32
    let i5 ← lift (~~~ i4)
    let here ← core.hint.black_box i5
    let i6 ← relation.late.least l
    let i7 ← lift (UScalar.hcast .I64 i6)
    let i8 ← lift (here &&& i7)
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) ends
    let i9 ← Array.index_usize a 0#usize
    let i10 ← lift (i9 ||| i8)
    let a1 ← Array.update a 0#usize i10
    let a2 ← params.TAILS
    let i11 ← Array.index_usize a2 l
    let i12 ← lift (UScalar.hcast .I64 i11)
    let i13 ← i12 - 1#i64
    let i14 ← lift (here &&& i13)
    let ends1 := deref_mut_back a1
    let (a3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) ends1
    let i15 ← Array.index_usize a3 1#usize
    let i16 ← lift (i15 ||| i14)
    let a4 ← Array.update a3 1#usize i16
    let i17 ← Array.index_usize radii l
    let i18 ← lift (here &&& i17)
    let ends2 := deref_mut_back1 a4
    let (a5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) ends2
    let i19 ← Array.index_usize a5 2#usize
    let i20 ← lift (i19 ||| i18)
    let a6 ← Array.update a5 2#usize i20
    let z := deref_mut_back2 a6
    ok (cont (iter1, z))

/-- [pingo::relation::late::entries]: loop 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.entries_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (radii : Array Std.I64 16#usize)
  (ends : zeroize.Zeroizing (Array Std.I64 3#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 3#usize))
  := do
  loop
    (fun (iter1, ends1) => relation.late.entries_loop0.body i radii iter1
      ends1)
    (iter, ends)

/-- [pingo::relation::late::entries]: loop body 1:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.entries_loop1.body
  (radii : Array Std.I64 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← Array.index_usize radii l
    let i1 ← lift (IScalar.cast .I128 i)
    let v1 ← alloc.vec.Vec.push v i1
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [pingo::relation::late::entries]: loop 1:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.entries_loop1
  (iter : core.ops.range.Range Std.Usize) (radii : Array Std.I64 16#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, out1) => relation.late.entries_loop1.body radii iter1 out1)
    (iter, out)

/-- [pingo::relation::late::entries]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.entries
  (d : params.Derived) (st : relation.Statement) (w : relation.Witness)
  (radii : Array Std.I64 16#usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.I128)) × Bool)
  := do
  let (plain, holds) ← relation.entries d st w
  let plain1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) plain
  let holds1 ← ct.secret core.core.marker.CopyBool holds
  let a := Array.repeat 3#usize 0#i64
  let ends ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let ends1 ←
    relation.late.entries_loop0 { start := 0#usize, «end» := params.SHELLS }
      w.shell radii ends
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) ends1
  let i ← Array.index_usize a1 2#usize
  let i1 ← lift (i ^^^ w.radius)
  let i2 ← lift (IScalar.hcast .U128 i1)
  let bad ← lift (0#u128 ||| i2)
  let i3 ← lift (core.num.U64.wrapping_add w.u st.shift)
  let i4 ← 1#u64 <<< params.RANK_BITS
  let i5 ← i4 - 1#u64
  let i6 ← lift (i3 &&& i5)
  let rank ← lift (UScalar.hcast .I64 i6)
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) ends1
  let i7 ← Array.index_usize a2 0#usize
  let above ← lift (core.num.I64.wrapping_sub rank i7)
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) ends1
  let i8 ← Array.index_usize a3 1#usize
  let under ← lift (core.num.I64.wrapping_sub i8 rank)
  let i9 ← lift (IScalar.cast .I128 above)
  let i10 ← lift (IScalar.cast .I128 under)
  let i11 ← lift (core.num.I128.wrapping_mul i9 i10)
  let (i12, bad1) ← relation.within i11 62#u32 bad
  let i13 ← i12 <<< 2#i32
  let n ← lift (i13 ||| 1#u128)
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) plain1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let i14 ← params.at.SQUARES + 3#usize
  let i15 ← lift (UScalar.cast .U64 n)
  let a4 ← squares.four i15
  let s1 ← lift (Array.to_slice a4)
  let (s2, bad2) ← relation.put s i14 s1 n bad1
  let i16 ← relation.late.ENTRIES
  let v1 := alloc.vec.Vec.with_capacity Std.I128 i16
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out
  let v3 := deref_mut_back1 s2
  let plain2 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) plain2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I128)
      v4 { «end» := relation.late.RADII }
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI128 v2 s3
  let out1 := deref_mut_back2 v5
  let out2 ←
    relation.late.entries_loop1 { start := 0#usize, «end» := params.SHELLS }
      radii out1
  let (v6, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out2
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) plain2
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.I128) v7 { start := relation.late.RADII }
  let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI128 v6 s4
  let out3 := deref_mut_back3 v8
  ok (out3, holds1 && (bad2 = 0#u128))

/-- [pingo::relation::late::claim]: loop body 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.claim_loop.body
  (b : Slice field.Fe) (x : Slice field.Fe)
  (iter : core.ops.range.Range Std.Usize) (c : relation.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relation.Claim)
    relation.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some l =>
    let i ← relation.late.SHELL_PLACE + l
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) 
        c.x i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) 
        c.x relation.late.RANK_PLACE
    let i1 ← relation.late.least l
    let f1 ← field.Fe.small i1
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 e
    let f3 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        c.x relation.late.RANK_PLACE
    let i2 ← relation.late.SHELL_PLACE + l
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) 
        c.y i2
    let f5 ← Slice.index_usize b relation.late.PICK
    let i3 ← relation.late.RADII + l
    let f6 ← Slice.index_usize x i3
    let f7 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f5 f6
    let f8 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f4 f7
    let i4 ← relation.late.SHELL_PLACE + l
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        c.y i4
    let v := index_mut_back1 f8
    let v1 := index_mut_back f3
    ok (cont (iter1, { c with x := v1, y := v }))

/-- [pingo::relation::late::claim]: loop 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.claim_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice field.Fe)
  (x : Slice field.Fe) (c : relation.Claim) :
  Result relation.Claim
  := do
  loop
    (fun (iter1, c1) => relation.late.claim_loop.body b x iter1 c1)
    (iter, c)

/-- [pingo::relation::late::claim]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.claim
  (d : params.Derived) (st : relation.Statement) (b : Slice field.Fe)
  (x : Slice field.Fe) (kappa : Slice field.Fe) (sums : Slice field.Fe)
  (x0 : field.Fe) :
  Result relation.Claim
  := do
  let i ← params.ENTRIES
  let v := alloc.vec.Vec.with_capacity field.Fe i
  let plain ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) plain
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fe) x { «end» := relation.late.RADII }
  let v2 ← alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone v1 s
  let plain1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) plain1
  let i1 ← relation.late.LEAF
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fe) x
      { start := i1 }
  let v4 ← alloc.vec.Vec.extend_from_slice field.Fe.Insts.CoreCloneClone v3 s1
  let plain2 := deref_mut_back1 v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) plain2
  let s2 := alloc.vec.Vec.deref v5
  let c ← relation.claim d st b s2 kappa sums x0
  let c1 ←
    relation.late.claim_loop { start := 0#usize, «end» := params.SHELLS } b x c
  let f ← Slice.index_usize b relation.late.PICK
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) plain2
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v6
      params.at.RADIUS
  let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
  let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add c1.z f2
  ok { c1 with z := f3 }

/-- [pingo::relation::late::first]: loop body 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.first_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) b
    let (f, s1) ← hash.field s
    let v1 ← alloc.vec.Vec.push v f
    let b1 := deref_mut_back v1
    ok (cont (iter1, s1, b1))

/-- [pingo::relation::late::first]: loop 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.first_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, s1, b1) => relation.late.first_loop.body iter1 s1 b1)
    (iter, s, b)

/-- [pingo::relation::late::first]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.first
  (st : relation.Statement) (masked : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (zeroize.Zeroizing (alloc.vec.Vec
    field.Fe)))
  := do
  let s ← relation.opening st masked
  let h := Array.repeat 64#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let i ← relation.late.EQUATIONS
  let v := alloc.vec.Vec.with_capacity field.Fe i
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v
  let i1 ← relation.late.EQUATIONS
  let h1 := to_slice_mut_back s3
  let b1 ← relation.late.first_loop { start := 0#usize, «end» := i1 } s2 b
  ok (h1, b1)

/-- [pingo::relation::late::prove]: loop body 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.prove_loop0.body
  (a : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (k : zeroize.Zeroizing (Array field.Fe 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array field.Fe 128#usize))) (zeroize.Zeroizing (Array field.Fe
    128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I128 i)
    let f ← field.Fe.signed i1
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize field.Fe.Insts.ZeroizeZeroize) k
    let a2 ← Array.update a1 t f
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::relation::late::prove]: loop 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 128#usize)
  (k : zeroize.Zeroizing (Array field.Fe 128#usize)) :
  Result (zeroize.Zeroizing (Array field.Fe 128#usize))
  := do
  loop
    (fun (iter1, k1) => relation.late.prove_loop0.body a iter1 k1)
    (iter, k)

/-- [pingo::relation::late::prove]: loop body 1:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.prove_loop1.body
  (a : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (s : zeroize.Zeroizing (Array field.Fe 13#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array field.Fe 13#usize))) (zeroize.Zeroizing (Array field.Fe 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let i ← Array.index_usize a l
    let i1 ← lift (UScalar.cast .U64 i)
    let f ← field.Fe.small i1
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 13#usize field.Fe.Insts.ZeroizeZeroize) s
    let a2 ← Array.update a1 l f
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::relation::late::prove]: loop 1:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 13#usize)
  (s : zeroize.Zeroizing (Array field.Fe 13#usize)) :
  Result (zeroize.Zeroizing (Array field.Fe 13#usize))
  := do
  loop
    (fun (iter1, s1) => relation.late.prove_loop1.body a iter1 s1)
    (iter, s)

/-- [pingo::relation::late::prove]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.prove
  (d : params.Derived) (st : relation.Statement) (w : relation.Witness)
  (entries : Slice Std.I128) (masked : Slice Std.I128) (fold : Slice field.Fe)
  :
  Result (zeroize.Zeroizing (Array field.Fe 19#usize))
  := do
  let v ← relation.as_bytes masked
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v1
  let (h, b) ← relation.late.first st s
  let v2 ← relation.lift entries
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v2
  let a := Array.repeat 128#usize field.Fe.ZERO
  let k ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      field.Fe.Insts.ZeroizeZeroize) a
  let a1 := Array.repeat 13#usize field.Fe.ZERO
  let s1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 13#usize
      field.Fe.Insts.ZeroizeZeroize) a1
  let k1 ←
    relation.late.prove_loop0 { start := 0#usize, «end» := params.KAPPA }
      w.kappa k
  let s2 ←
    relation.late.prove_loop1 { start := 0#usize, «end» := params.SCORE_BITS }
      w.sums s1
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) b
  let s3 := alloc.vec.Vec.deref v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) x
  let s4 := alloc.vec.Vec.deref v4
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize field.Fe.Insts.ZeroizeZeroize) k1
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice field.Fe)) a2 ()
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      13#usize field.Fe.Insts.ZeroizeZeroize) s2
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice field.Fe)) a3 ()
  let i ← 2#usize * relation.LEVELS
  let f ← Slice.index_usize fold i
  let c ← relation.late.claim d st s3 s4 s5 s6 f
  relation.sealed.fold c h fold

/-- [pingo::relation::late::point]: loop body 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.late.point_loop.body
  (masked : Slice Std.I128) (masks : Slice field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) x
    let i1 ← Slice.index_usize masked i
    let i2 ← relation.late.centre i
    let i3 ← i1 + i2
    let f ← field.Fe.signed i3
    let f1 ← Slice.index_usize masks i
    let f2 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let v1 ← alloc.vec.Vec.push v f2
    let x1 := deref_mut_back v1
    ok (cont (iter1, x1))

/-- [pingo::relation::late::point]: loop 0:
    Source: 'glaze/shared/src/relation/late.rs' -/
@[rust_loop]
def _root_.pingo.relation.late.point_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.I128)
  (masks : Slice field.Fe) (x : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, x1) => relation.late.point_loop.body masked masks iter1 x1)
    (iter, x)

/-- [pingo::relation::late::point]:
    Source: 'glaze/shared/src/relation/late.rs' -/
def _root_.pingo.relation.late.point
  (d : params.Derived) (st : relation.Statement) (masked : Slice Std.I128)
  (folding : Array field.Fe 19#usize) (masks : Slice field.Fe)
  (fold : Slice field.Fe) (kappa : Slice field.Fe)
  (sums : Array field.Fe 13#usize) :
  Result field.Fe
  := do
  let v ← relation.as_bytes masked
  let s := alloc.vec.Vec.deref v
  let (h, b) ← relation.late.first st s
  let i ← relation.late.ENTRIES
  let v1 := alloc.vec.Vec.with_capacity field.Fe i
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v1
  let i1 ← relation.late.ENTRIES
  let x1 ←
    relation.late.point_loop { start := 0#usize, «end» := i1 } masked masks x
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) b
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) x1
  let s2 := alloc.vec.Vec.deref v3
  let s3 ← lift (Array.to_slice sums)
  let i2 ← 2#usize * relation.LEVELS
  let f ← Slice.index_usize fold i2
  let c ← relation.late.claim d st s1 s2 kappa s3 f
  relation.check c h folding fold

end pingo
