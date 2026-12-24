-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingRelation.Types
import Rust.GlazeLastingRelation.Models
import Rust.GlazeLastingRelation.Funs.GlazeJoinedSrcArgument
import Rust.GlazeLastingRelation.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::relation::PLAIN]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.PLAIN : glaze_joined.form.Params :=
  {
    glaze_joined.form.NARROW.block
      with
      width := 25#usize, rows := 84#usize, layers := 3#usize
  }

/-- [glaze_lasting::relation::TOSSED]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.TOSSED : glaze_joined.form.Params :=
  {
    relation.PLAIN
      with
      width := 26#usize,
      rows := 81#usize,
      log_leaves := 13#u32,
      positions := 11#usize,
      tests := 12#usize,
      work := (Array.make 2#usize [ 8#u32, 0#u32 ])
  }

/-- [glaze_lasting::relation::tossed::P]
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.tossed.P : glaze_joined.form.Params := relation.TOSSED

/-- [glaze_lasting::relation::LATER]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.LATER : Std.Usize := 133#usize

/-- [glaze_lasting::relation::at::HELD]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.HELD : Std.Usize := 810#usize

/-- [glaze_lasting::relation::at::BITS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.BITS : Std.Usize := 595#usize

/-- [glaze_lasting::relation::BITS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.BITS : Result Std.Usize := relation.at.HELD - relation.at.BITS

/-- [glaze_lasting::relation::LEAF]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.LEAF : Std.Usize := 264#usize

/-- [glaze_lasting::relation::TEST]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.TEST : glaze_joined.form.Test := glaze_joined.form.NARROW.test

/-- [glaze_lasting::relation::SENT]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.SENT : Result Std.Usize := do
  let i ← relation.LEAF + relation.TEST.rows
  let i1 ← i + relation.LATER
  let i2 ← 44#usize * i1
  let i3 ← i2 + 256#usize
  let i4 ← lift (UScalar.cast .Usize relation.TEST.z_bits)
  let i5 ← i4 * relation.TEST.rows
  let i6 ← i3 + i5
  let i7 ← relation.BITS
  i6 + i7

/-- [glaze_lasting::relation::tossed::AT_POINT]
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.tossed.AT_POINT : Result Std.Usize := do
  let i ← glaze_joined.form.Params.columns relation.tossed.P
  let i1 ← i - relation.tossed.P.combinations
  let i2 ← relation.tossed.P.layers * relation.tossed.P.positions
  i1 + i2

/-- [glaze_lasting::relation::tossed::FIRST]
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.tossed.FIRST : Result Std.Usize := do
  let i ← glaze_joined.form.Params.degree relation.tossed.P
  let i1 ← relation.tossed.P.combinations * i
  let i2 ← relation.tossed.AT_POINT
  let i3 ← relation.tossed.P.points * i2
  let i4 ← i1 + i3
  let i5 ← 44#usize * i4
  let i6 ← relation.SENT
  let i7 ← i6 + i5
  let i8 ← i7 + 32#usize
  core.num.Usize.div_ceil i8 8#usize

/-- [glaze_lasting::relation::tossed::SECOND]
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.tossed.SECOND : Result Std.Usize := do
  let i ← glaze_joined.form.Params.test_length relation.tossed.P
  let i1 ← relation.tossed.P.tests * i
  let i2 ← relation.tossed.P.positions * relation.tossed.P.layers
  let i3 ← i2 * relation.tossed.P.width
  let i4 ← i1 + i3
  let i5 ← 44#usize * i4
  core.num.Usize.div_ceil i5 8#usize

/-- [glaze_lasting::relation::tossed::WORDS]
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.tossed.WORDS : Std.Usize := 64#usize

/-- [glaze_lasting::relation::whole]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.whole_loop.body
  (kappa : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 256#usize))) (zeroize.Zeroizing (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize kappa t
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← lift (IScalar.cast .I64 i)
    let a1 ← Array.update a t i1
    let i2 ← Array.index_usize kappa t
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← core.num.I64.wrapping_neg i3
    let out1 := deref_mut_back a1
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out1
    let i5 ← 256#usize - t
    let a3 ← Array.update a2 i5 i4
    let z := deref_mut_back1 a3
    ok (cont (iter1, z))

/-- [glaze_lasting::relation::whole]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.whole_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I32 128#usize)
  (out : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => relation.whole_loop.body kappa iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::whole]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.whole
  (kappa : Array Std.I32 128#usize) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i64
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← Array.index_usize kappa 0#usize
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) out
  let i1 ← lift (IScalar.cast .I64 i)
  let a2 ← Array.update a1 0#usize i1
  let z := deref_mut_back a2
  relation.whole_loop { start := 1#usize, «end» := 128#usize } kappa z

/-- [glaze_lasting::relation::residues]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.residues_loop.body
  (x : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let f ← glaze_proof.field.Fp.from_i64 i1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [glaze_lasting::relation::residues]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.residues_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1) => relation.residues_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::residues]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.residues
  (x : Slice Std.I64) : Result (alloc.vec.Vec glaze_proof.field.Fp) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
  let i1 := Slice.len x
  relation.residues_loop { start := 0#usize, «end» := i1 } x out

/-- [glaze_lasting::relation::at_roots]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.at_roots_loop.body
  (psi : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (x : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze_proof.field.Fp) (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some t =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v t
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign f x
    let x1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign x psi
    let v1 := index_mut_back f1
    ok (cont (iter1, v1, x1))

/-- [glaze_lasting::relation::at_roots]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.at_roots_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (psi : glaze_proof.field.Fp)
  (x : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1, x1) => relation.at_roots_loop.body psi iter1 v1 x1)
    (iter, v, x)

/-- [glaze_lasting::relation::at_roots]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.at_roots
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let psi ← glaze_proof.field.Fp.root_of_unity 512#usize
  let v1 ←
    relation.at_roots_loop { start := 0#usize, «end» := 256#usize } v psi
      glaze_proof.field.Fp.ONE
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let f ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul psi psi
  let s1 ← glaze_proof.poly.ntt s f
  ok (deref_mut_back s1)

/-- [glaze_lasting::relation::BOUNDS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.BOUNDS : Array Std.I64 2#usize :=
  Array.make 2#usize [ 29524#i64, 364#i64 ]

/-- [glaze_lasting::relation::digits]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.digits
  (t : Std.Usize) : Result (Std.Usize × Std.Usize × Std.I64) := do
  if t = 0#usize
  then
    let i ← Array.index_usize relation.BOUNDS 0#usize
    ok (relation.at.HELD, 16#usize, i)
  else
    let i ← relation.at.HELD + 16#usize
    let i1 ← t - 1#usize
    let i2 ← 10#usize * i1
    let i3 ← i + i2
    let i4 ← Array.index_usize relation.BOUNDS 1#usize
    ok (i3, 10#usize, i4)

/-- [glaze_lasting::relation::hold]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.hold_loop0_loop0.body
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← glaze_proof.field.Fp.new i2
    let i3 ← first + i
    let s ← Slice.update v i3 f
    ok (cont (iter1, s))

/-- [glaze_lasting::relation::hold]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.hold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice glaze_proof.field.Fp)
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) (first : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => relation.hold_loop0_loop0.body bits first iter1 v1)
    (iter, v)

/-- [glaze_lasting::relation::hold]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.hold_loop0.body
  (kappa : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Slice glaze_proof.field.Fp)
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) (left : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × (zeroize.Zeroizing (Array Std.U8 16#usize)) ×
    Std.U64) (Std.U64 × (Slice glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, v))
  | some t =>
    let (first, n, bound) ← relation.digits t
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← i1 + bound
    let i3 ← lift (IScalar.hcast .U64 bound)
    let i4 ← 2#u64 * i3
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := n }
    let (i5, s1) ← glaze_joined.range.split i2 i4 s
    let left1 ← lift (left ||| i5)
    let a1 := index_mut_back s1
    let bits1 := deref_mut_back a1
    let v1 ←
      relation.hold_loop0_loop0 { start := 0#usize, «end» := n } v bits1 first
    ok (cont (iter1, v1, bits1, left1))

/-- [glaze_lasting::relation::hold]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.hold_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I32 128#usize)
  (v : Slice glaze_proof.field.Fp)
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) (left : Std.U64) :
  Result (Std.U64 × (Slice glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, v1, bits1, left1) => relation.hold_loop0.body kappa iter1 v1
      bits1 left1)
    (iter, v, bits, left)

/-- [glaze_lasting::relation::hold]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.hold
  (kappa : Array Std.I32 128#usize) (v : Slice glaze_proof.field.Fp) :
  Result (Std.U64 × (Slice glaze_proof.field.Fp))
  := do
  let z ← relation.whole kappa
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a ()
  let v1 ← relation.residues s
  let v2 ← relation.at_roots v1
  let hat ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v2
  let (s1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice glaze_proof.field.Fp) v
      { «end» := 128#usize }
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) hat
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) v3 { «end» := 128#usize }
  let s3 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s1 s2
  let a1 := Array.repeat 16#usize 0#u8
  let bits ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let v4 := index_mut_back s3
  relation.hold_loop0 { start := 0#usize, «end» := 128#usize } kappa v4 bits
    0#u64

/-- [glaze_lasting::relation::at::END]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.END : Std.Usize := 2096#usize

/-- [glaze_lasting::relation::at::PAD]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.PAD : Std.Usize := 128#usize

/-- [glaze_lasting::relation::committed]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.committed_loop0.body
  (bytes : zeroize.Zeroizing (Array Std.U8 27#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 27#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i1 ← i / 8#usize
    let i2 ← Array.index_usize a i1
    let i3 ← i % 8#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u8)
    let i6 ← lift (UScalar.cast .U64 i5)
    let f ← glaze_proof.field.Fp.new i6
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let i7 ← relation.at.BITS + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i7
    let v2 := index_mut_back f
    let v3 := deref_mut_back v2
    ok (cont (iter1, v3))

/-- [glaze_lasting::relation::committed]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.committed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bytes : zeroize.Zeroizing (Array Std.U8 27#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, v1) => relation.committed_loop0.body bytes iter1 v1)
    (iter, v)

/-- [glaze_lasting::relation::committed]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.committed_loop1.body
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, v))
  | some i =>
    let (f, coins1) ← glaze_proof.hash.sample_fp coins
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i
    let v2 := index_mut_back f
    let v3 := deref_mut_back v2
    ok (cont (iter1, coins1, v3))

/-- [glaze_lasting::relation::committed]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.committed_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, v1) => relation.committed_loop1.body iter1 coins1 v1)
    (iter, coins, v)

/-- [glaze_lasting::relation::committed]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.committed_loop2.body
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, coins))
  | some i =>
    let (f, coins1) ← glaze_proof.hash.sample_fp coins
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i
    let v2 := index_mut_back f
    let v3 := deref_mut_back v2
    ok (cont (iter1, coins1, v3))

/-- [glaze_lasting::relation::committed]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.committed_loop2
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, v1) => relation.committed_loop2.body iter1 coins1 v1)
    (iter, coins, v)

/-- [glaze_lasting::relation::committed]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.committed
  (p : glaze_joined.form.Params) (block : relation.Block)
  (coins : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  let i ← p.rows * p.width
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let v1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 27#usize 0#u8
  let bytes ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 27#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 27#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (coins1, s1) ← mldsa.keccak.Stream.squeeze coins s
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
  let (_, s3) ← relation.hold block.kappa s2
  let i1 ← relation.BITS
  let v3 := deref_mut_back2 s3
  let v4 := deref_mut_back1 v3
  let a2 := index_mut_back s1
  let bytes1 := deref_mut_back a2
  let v5 ← relation.committed_loop0 { start := 0#usize, «end» := i1 } v4 bytes1
  let (coins2, v6) ←
    relation.committed_loop1
      { start := relation.at.PAD, «end» := relation.at.BITS } coins1 v5
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v6
  let i2 := alloc.vec.Vec.len v7
  relation.committed_loop2 { start := relation.at.END, «end» := i2 } coins2 v6

/-- [glaze_lasting::relation::PAIRED]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.PAIRED : Std.Usize := 6#usize

/-- [glaze_lasting::relation::FACTORS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.FACTORS : Std.Usize := 131#usize

/-- [glaze_lasting::relation::place]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.place
  (p : glaze_joined.form.Params) (entry : Std.Usize) : Result Std.Usize := do
  let i ← relation.PAIRED * p.width
  let gap ← i - relation.FACTORS
  if entry < relation.FACTORS
  then ok entry
  else
    let i1 ← 2#usize * relation.FACTORS
    let i2 ← i1 + gap
    if entry >= i2
    then ok entry
    else
      let i3 ← 2#usize * relation.FACTORS
      if entry < i3
      then entry + gap
      else entry - relation.FACTORS

/-- [glaze_lasting::relation::placed]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.placed_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize) (v : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i9 =>
    let f ← Slice.index_usize v i9
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let i10 ←
      relation.place
        {
          digest := i,
          width := i1,
          rows := i2,
          layers := i3,
          points := i4,
          combinations := i5,
          log_leaves := i6,
          positions := i7,
          tests := i8,
          work := a
        } i9
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i10
    let v2 := index_mut_back f
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting::relation::placed]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.placed_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : Slice glaze_proof.field.Fp)
  (out : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, out1) => relation.placed_loop.body i i1 i2 i3 i4 i5 i6 i7 i8 a
      v iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::placed]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.placed
  (p : glaze_joined.form.Params) (v : Slice glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let i ← p.rows * p.width
  let v1 ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let i1 := Slice.len v
  relation.placed_loop { start := 0#usize, «end» := i1 } p.digest p.width
    p.rows p.layers p.points p.combinations p.log_leaves p.positions 
    p.tests p.work v out

/-- [glaze_lasting::relation::SQUARED]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.SQUARED : Std.Usize := 13#usize

/-- [glaze_lasting::relation::setup]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.setup_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs1)
  | some r =>
    let pairs2 ← alloc.vec.Vec.push pairs1 (r, r)
    ok (cont (iter1, pairs2))

/-- [glaze_lasting::relation::setup]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.setup_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs2) => relation.setup_loop0.body iter1 pairs2)
    (iter, pairs1)

/-- [glaze_lasting::relation::setup]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.setup_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs1)
  | some r =>
    let i ← r + relation.PAIRED
    let pairs2 ← alloc.vec.Vec.push pairs1 (r, i)
    ok (cont (iter1, pairs2))

/-- [glaze_lasting::relation::setup]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.setup_loop1
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs2) => relation.setup_loop1.body iter1 pairs2)
    (iter, pairs1)

/-- [glaze_lasting::relation::setup]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.setup_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs1)
  | some r =>
    let pairs2 ← alloc.vec.Vec.push pairs1 (r, r)
    ok (cont (iter1, pairs2))

/-- [glaze_lasting::relation::setup]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.setup_loop2
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs2) => relation.setup_loop2.body iter1 pairs2)
    (iter, pairs1)

/-- [glaze_lasting::relation::setup]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.setup
  (p : glaze_joined.form.Params) : Result glaze_joined.argument.Setup := do
  let pairs1 := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) p.rows
  let pairs2 ←
    relation.setup_loop0 { start := 0#usize, «end» := relation.PAIRED } pairs1
  let pairs3 ←
    relation.setup_loop1 { start := 0#usize, «end» := relation.PAIRED } pairs2
  let pairs4 ←
    relation.setup_loop2 { start := relation.SQUARED, «end» := p.rows } pairs3
  glaze_joined.argument.Setup.new p pairs4

/-- [glaze_lasting::relation::tossed::root]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.root
  (block : relation.Block) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice block.context)
  let coins ← glaze_joined.argument.coins s block.seed
  let (z, coins1) ← relation.committed relation.tossed.P block coins
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let v1 ← relation.placed relation.tossed.P s1
  let s2 ← relation.setup relation.tossed.P
  let s3 ← lift (Array.to_slice block.context)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let s4 := alloc.vec.Vec.deref v2
  let (p, _) ← glaze_joined.argument.root s2 s3 s4 coins1
  ok p

/-- [glaze_lasting::relation::tossed::digest]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.digest
  (block : relation.Block) (root : Array Std.U8 64#usize)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice block.context)
  let coins ← glaze_joined.argument.coins s block.seed
  let (z, coins1) ← relation.committed relation.tossed.P block coins
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let v1 ← relation.placed relation.tossed.P s1
  let s2 ← relation.setup relation.tossed.P
  let s3 ← lift (Array.to_slice block.context)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let s4 := alloc.vec.Vec.deref v2
  let (a, _) ← glaze_joined.argument.digest_under s2 s3 s4 coins1 root gamma
  ok a

/-- [glaze_lasting::relation::tossed::coefficients]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.coefficients
  (early : Array Std.U8 64#usize) (context : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 26#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 99#u8, 111#u8, 101#u8, 102#u8,
        102#u8, 105#u8, 99#u8, 105#u8, 101#u8, 110#u8, 116#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice early)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ← mldsa.keccak.Xof.absorb_string x1 context
  let s2 ← mldsa.keccak.Xof.finish x2
  let i ← glaze_joined.form.Params.layer relation.tossed.P
  let i1 ← relation.tossed.P.layers * i
  let (v, _) ← glaze_proof.hash.sample_rows s2 relation.tossed.P.tests i1
  ok v

/-- [glaze_lasting::relation::tossed::distinct]: loop body 0:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.tossed.distinct_loop.body
  (words : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := alloc.vec.Vec.len out
    if i1 < relation.tossed.P.positions
    then
      let s := alloc.vec.Vec.deref out
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          words i
      let i3 ← lift (UScalar.cast .Usize i2)
      let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s i3
      if b
      then ok (cont (iter1, out))
      else
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            words i
        let i5 ← lift (UScalar.cast .Usize i4)
        let out1 ← alloc.vec.Vec.push out i5
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting::relation::tossed::distinct]: loop 0:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.tossed.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => relation.tossed.distinct_loop.body words iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::tossed::distinct]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.distinct
  (bytes : Slice Std.U8) : Result (Option (Array Std.Usize 11#usize)) := do
  let o ←
    glaze_joined.wire.unpack_bits bytes relation.tossed.P.log_leaves
      relation.tossed.WORDS
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out :=
      alloc.vec.Vec.with_capacity Std.Usize relation.tossed.P.positions
    let out1 ←
      relation.tossed.distinct_loop
        { start := 0#usize, «end» := relation.tossed.WORDS } val out
    let i := alloc.vec.Vec.len out1
    if i < relation.tossed.P.positions
    then ok none
    else
      let rising := Array.repeat 11#usize 0#usize
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rising)
      let s1 := alloc.vec.Vec.deref out1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyUsize s s1
      let rising1 := to_slice_mut_back s2
      let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut rising1)
      let s4 ← core.slice.Slice.sort_unstable core.cmp.OrdUsize s3
      let rising2 := to_slice_mut_back1 s4
      ok (some rising2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.Usize 11#usize) residual

/-- [glaze_lasting::relation::tossed::positions]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.positions
  (sid : Array Std.U8 64#usize) (block : Std.Usize)
  (view : Array Std.U8 64#usize) (secrets : Slice Std.U8) (party : Std.Usize) :
  Result (Option (Array Std.Usize 11#usize))
  := do
  let i ← lift (UScalar.cast .U32 block)
  let block1 ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U16 party)
  let party1 ← lift (core.num.U16.to_le_bytes i1)
  let bytes := Array.repeat 104#usize 0#u8
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice block1)
  let s2 ← lift (Array.to_slice view)
  let s3 ← lift (Array.to_slice party1)
  let s4 ←
    lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, secrets, s3 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/positions") s4
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (_, s6) ← glaze.draw.Draw.fill d s5
  let bytes1 := to_slice_mut_back s6
  let s7 ← lift (Array.to_slice bytes1)
  relation.tossed.distinct s7

/-- [glaze_lasting::relation::tossed::string]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.string
  (st : relation.Statement) (block : Array Std.U8 64#usize)
  (first : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 102#u8, 105#u8, 114#u8, 115#u8,
        116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let out := Array.repeat 64#usize 0#u8
  let s1 ← lift (Array.to_slice st.context)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := relation.tossed.P.digest }
  let x2 ← mldsa.keccak.Xof.absorb x1 s2
  let s3 ← lift (Array.to_slice st.binding)
  let x3 ← mldsa.keccak.Xof.absorb x2 s3
  let x4 ← mldsa.keccak.Xof.absorb x3 first
  let s4 ← mldsa.keccak.Xof.finish x4
  let (s5, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := relation.tossed.P.digest }
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  ok (index_mut_back s6)

/-- [glaze_lasting::relation::absorb_later]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.absorb_later
  (t : glaze_proof.hash.Transcript) (m : relation.Sent) :
  Result glaze_proof.hash.Transcript
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 122#u8 ]))
  let s1 := alloc.vec.Vec.deref m.z
  let v ← relation.residues s1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v1
  let t1 ← glaze_proof.hash.Transcript.absorb_fps t s s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 108#u8, 97#u8, 116#u8, 101#u8, 114#u8 ]))
  let s4 := alloc.vec.Vec.deref m.later
  let t2 ← glaze_proof.hash.Transcript.absorb_fps t1 s3 s4
  let s5 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 98#u8, 105#u8, 116#u8, 115#u8 ]))
  let s6 := alloc.vec.Vec.deref m.flips
  glaze_proof.hash.Transcript.absorb t2 s5 s6

/-- [glaze_lasting::relation::with_mask]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.with_mask
  (t : glaze_proof.hash.Transcript) (masked : Slice glaze_proof.field.Fp) :
  Result (glaze_proof.hash.Transcript × mldsa.keccak.Stream)
  := do
  let t1 ← glaze_proof.hash.Transcript.Insts.CoreCloneClone.clone t
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        109#u8, 97#u8, 115#u8, 107#u8, 101#u8, 100#u8, 32#u8, 121#u8
        ]))
  let t2 ← glaze_proof.hash.Transcript.absorb_fps t1 s masked
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 109#u8, 97#u8, 116#u8, 114#u8, 105#u8, 120#u8 ]))
  let s2 ← glaze_proof.hash.Transcript.stream t2 s1
  ok (t2, s2)

/-- [glaze_lasting::relation::at::TOP]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.TOP : Std.Usize := 261#usize

/-- [glaze_lasting::relation::at::N1]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.N1 : Std.Usize := 260#usize

/-- [glaze_lasting::relation::at::LAST]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.LAST : Std.Usize := 259#usize

/-- [glaze_lasting::relation::at::PHI]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.PHI : Std.Usize := 131#usize

/-- [glaze_lasting::relation::at::RADIUS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.RADIUS : Std.Usize := 129#usize

/-- [glaze_lasting::relation::later_entry]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.later_entry (i : Std.Usize) : Result Std.Usize := do
  if i < 128#usize
  then relation.at.PHI + i
  else
    let i1 ← i - 128#usize
    Array.index_usize
      (Array.make 5#usize [
        relation.at.PAD, relation.at.RADIUS, relation.at.LAST, relation.at.N1,
        relation.at.TOP
        ]) i1

/-- [glaze_lasting::relation::after_test]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.after_test_loop0.body
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (m : relation.Sent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relation.Sent)
    relation.Sent)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let i1 ← relation.later_entry i
    let f ← Slice.index_usize w i1
    let i2 ← relation.later_entry i
    let f1 ← Slice.index_usize mask i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let v ← alloc.vec.Vec.push m.later f2
    ok (cont (iter1, { m with later := v }))

/-- [glaze_lasting::relation::after_test]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.after_test_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (m : relation.Sent) :
  Result relation.Sent
  := do
  loop
    (fun (iter1, m1) => relation.after_test_loop0.body mask w iter1 m1)
    (iter, m)

/-- [glaze_lasting::relation::after_test]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.after_test_loop1.body
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (m : relation.Sent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relation.Sent)
    relation.Sent)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let f ← Slice.index_usize w i
    let i1 ← glaze_proof.field.Fp.to_u64 f
    let f1 ← Slice.index_usize mask i
    let i2 ← glaze_proof.field.Fp.to_u64 f1
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← lift (UScalar.cast .U8 i4)
    let v ← alloc.vec.Vec.push m.flips i5
    ok (cont (iter1, { m with flips := v }))

/-- [glaze_lasting::relation::after_test]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.after_test_loop1
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (m : relation.Sent) :
  Result relation.Sent
  := do
  loop
    (fun (iter1, m1) => relation.after_test_loop1.body mask w iter1 m1)
    (iter, m)

/-- [glaze_lasting::relation::after_test]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.after_test
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (m : relation.Sent) (t : glaze_proof.hash.Transcript) :
  Result (glaze_proof.hash.Transcript × relation.Sent)
  := do
  let m1 ←
    relation.after_test_loop0 { start := 0#usize, «end» := relation.LATER }
      mask w m
  let m2 ←
    relation.after_test_loop1
      { start := relation.at.BITS, «end» := relation.at.HELD } mask w m1
  let s := alloc.vec.Vec.deref m2.masked
  let (t1, _) ← relation.with_mask t s
  let t2 ← relation.absorb_later t1 m2
  ok (t2, m2)

/-- [glaze_lasting::relation::write_entries]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.write_entries_loop0.body
  (v : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (w : glaze_joined.argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Writer) glaze_joined.argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
    let i1 ← relation.TEST.z_bits - 1#u32
    let i2 ← 1#i64 <<< i1
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let moved ← lift (IScalar.hcast .U64 i3)
    let i4 ← 1#u64 <<< relation.TEST.z_bits
    let i5 ← i4 - 1#u64
    let i6 ← lift (moved &&& i5)
    let w1 ← glaze_joined.argument.Writer.bits w i6 relation.TEST.z_bits
    ok (cont (iter1, w1))

/-- [glaze_lasting::relation::write_entries]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.write_entries_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (w : glaze_joined.argument.Writer) :
  Result glaze_joined.argument.Writer
  := do
  loop
    (fun (iter1, w1) => relation.write_entries_loop0.body v iter1 w1)
    (iter, w)

/-- [glaze_lasting::relation::write_entries]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.write_entries_loop1.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (w : glaze_joined.argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Writer) glaze_joined.argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let w1 ← glaze_joined.argument.Writer.bits w i2 1#u32
    ok (cont (iter1, w1))

/-- [glaze_lasting::relation::write_entries]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.write_entries_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (w : glaze_joined.argument.Writer) :
  Result glaze_joined.argument.Writer
  := do
  loop
    (fun (iter1, w1) => relation.write_entries_loop1.body v iter1 w1)
    (iter, w)

/-- [glaze_lasting::relation::write_entries]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.write_entries
  (m : relation.Sent) (w : glaze_joined.argument.Writer) :
  Result glaze_joined.argument.Writer
  := do
  let s := alloc.vec.Vec.deref m.leaf
  let w1 ← glaze_joined.argument.Writer.fps w s
  let s1 ← lift (Array.to_slice m.salt)
  let w2 ← glaze_joined.argument.Writer.bytes w1 s1
  let s2 := alloc.vec.Vec.deref m.masked
  let w3 ← glaze_joined.argument.Writer.fps w2 s2
  let i := alloc.vec.Vec.len m.z
  let w4 ← relation.write_entries_loop0 { start := 0#usize, «end» := i } m.z w3
  let s3 := alloc.vec.Vec.deref m.later
  let w5 ← glaze_joined.argument.Writer.fps w4 s3
  let i1 ← relation.BITS
  relation.write_entries_loop1 { start := 0#usize, «end» := i1 } m.flips w5

/-- [glaze_lasting::relation::at::A]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.A : Std.Usize := 338#usize

/-- [glaze_lasting::relation::at::E]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.E : Std.Usize := 263#usize

/-- [glaze_lasting::relation::at::FIRST]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.FIRST : Std.Usize := 262#usize

/-- [glaze_lasting::relation::at::SECOND]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.SECOND : Std.Usize := 130#usize

/-- [glaze_lasting::relation::leaf_entry]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.leaf_entry (i : Std.Usize) : Result Std.Usize := do
  if 0#usize <= i
  then
    if i < 257#usize
    then relation.at.A + i
    else
      match i.val with
      | 257 => ok relation.at.FIRST
      | 258 => ok relation.at.SECOND
      | _ => let i1 ← relation.at.E + i
             i1 - 259#usize
  else
    match i.val with
    | 257 => ok relation.at.FIRST
    | 258 => ok relation.at.SECOND
    | _ => let i1 ← relation.at.E + i
           i1 - 259#usize

/-- [glaze_lasting::relation::at::Y]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.Y : Std.Usize := 268#usize

/-- [glaze_lasting::relation::offsets]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.offsets_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize) (m : relation.Sent)
  (iter : core.ops.range.Range Std.Usize)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (relation.Sent × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, d))
  | some i9 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) m.leaf i9
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) d
    let i10 ← relation.leaf_entry i9
    let i11 ←
      relation.place
        {
          digest := i,
          width := i1,
          rows := i2,
          layers := i3,
          points := i4,
          combinations := i5,
          log_leaves := i6,
          positions := i7,
          tests := i8,
          work := a
        } i10
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i11
    let v1 := index_mut_back f
    let d1 := deref_mut_back v1
    ok (cont (iter1, d1))

/-- [glaze_lasting::relation::offsets]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.offsets_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (m : relation.Sent)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (relation.Sent × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, d1) => relation.offsets_loop0.body i i1 i2 i3 i4 i5 i6 i7 i8 a
      m iter1 d1)
    (iter, d)

/-- [glaze_lasting::relation::offsets]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.offsets_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v j
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) d
    let i9 ← relation.at.Y + j
    let i10 ←
      relation.place
        {
          digest := i,
          width := i1,
          rows := i2,
          layers := i3,
          points := i4,
          combinations := i5,
          log_leaves := i6,
          positions := i7,
          tests := i8,
          work := a
        } i9
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i10
    let v2 := index_mut_back f
    let d1 := deref_mut_back v2
    ok (cont (iter1, d1))

/-- [glaze_lasting::relation::offsets]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.offsets_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, d1) => relation.offsets_loop1.body i i1 i2 i3 i4 i5 i6 i7 i8 a
      v iter1 d1)
    (iter, d)

/-- [glaze_lasting::relation::offsets]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.offsets_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i9 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i9
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) d
    let i10 ← relation.later_entry i9
    let i11 ←
      relation.place
        {
          digest := i,
          width := i1,
          rows := i2,
          layers := i3,
          points := i4,
          combinations := i5,
          log_leaves := i6,
          positions := i7,
          tests := i8,
          work := a
        } i10
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i11
    let v2 := index_mut_back f
    let d1 := deref_mut_back v2
    ok (cont (iter1, d1))

/-- [glaze_lasting::relation::offsets]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.offsets_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, d1) => relation.offsets_loop2.body i i1 i2 i3 i4 i5 i6 i7 i8 a
      v iter1 d1)
    (iter, d)

/-- [glaze_lasting::relation::offsets]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.offsets
  (p : glaze_joined.form.Params) (m : relation.Sent) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let i ← p.rows * p.width
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let d ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (m1, d1) ←
    relation.offsets_loop0 { start := 0#usize, «end» := relation.LEAF }
      p.digest p.width p.rows p.layers p.points p.combinations p.log_leaves
      p.positions p.tests p.work m d
  let i1 := alloc.vec.Vec.len m1.masked
  let d2 ←
    relation.offsets_loop1 { start := 0#usize, «end» := i1 } p.digest 
      p.width p.rows p.layers p.points p.combinations p.log_leaves p.positions
      p.tests p.work m1.masked d1
  relation.offsets_loop2 { start := 0#usize, «end» := relation.LATER } 
    p.digest p.width p.rows p.layers p.points p.combinations p.log_leaves
    p.positions p.tests p.work m1.later d2

/-- [glaze_lasting::relation::square]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.square
  (p : glaze_joined.form.Params) (entry : Std.Usize) : Result Std.Usize := do
  if entry < relation.FACTORS
  then ok entry
  else
    let i ← 2#usize * relation.PAIRED
    let i1 ← relation.SQUARED - i
    let i2 ← i1 * p.width
    entry - i2

/-- [glaze_lasting::relation::back_from_roots]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.back_from_roots_loop.body
  (psi : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (h : alloc.vec.Vec glaze_proof.field.Fp) (x : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze_proof.field.Fp) (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some t =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) h t
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign f x
    let x1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign x psi
    let h1 := index_mut_back f1
    ok (cont (iter1, h1, x1))

/-- [glaze_lasting::relation::back_from_roots]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.back_from_roots_loop
  (iter : core.ops.range.Range Std.Usize)
  (h : alloc.vec.Vec glaze_proof.field.Fp) (psi : glaze_proof.field.Fp)
  (x : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, h1, x1) => relation.back_from_roots_loop.body psi iter1 h1 x1)
    (iter, h, x)

/-- [glaze_lasting::relation::back_from_roots]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.back_from_roots
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let psi ← glaze_proof.field.Fp.root_of_unity 512#usize
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut h)
  let f ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul psi psi
  let s1 ← glaze_proof.poly.ntt s f
  let h1 := deref_mut_back s1
  relation.back_from_roots_loop { start := 0#usize, «end» := 256#usize } h1 psi
    glaze_proof.field.Fp.ONE

/-- [glaze_lasting::relation::NORMED]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.NORMED : Result Std.Usize := relation.BITS

/-- [glaze_lasting::relation::ROOTS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.ROOTS : Result Std.Usize := do let i ← relation.NORMED
                                                                 i + 9#usize

/-- [glaze_lasting::relation::LAST_ROW]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.LAST_ROW : Result Std.Usize := do
  let i ← relation.ROOTS
  i + 128#usize

/-- [glaze_lasting::relation::LINKS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.LINKS : Result Std.Usize := do
  let i ← relation.LAST_ROW
  i + 4#usize

/-- [glaze_lasting::relation::TESTS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.TESTS : Result Std.Usize := do let i ← relation.LINKS
                                                                 i + 4#usize

/-- [glaze_lasting::relation::HATS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.HATS : Result Std.Usize := do
  let i ← relation.TESTS
  i + relation.TEST.rows

/-- [glaze_lasting::relation::DIGITS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.DIGITS : Result Std.Usize := do
  let i ← relation.HATS
  i + 128#usize

/-- [glaze_lasting::relation::at::KAPPA]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.KAPPA : Std.Usize := 0#usize

/-- [glaze_lasting::relation::sum_kappa]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_kappa_loop0.body
  (gamma : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : glaze_joined.argument.Sum) (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp))
    (glaze_joined.argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, h))
  | some j =>
    let i ← relation.at.KAPPA + j
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i
    let i1 ← relation.HATS
    let i2 ← i1 + j
    let f1 ← Slice.index_usize gamma i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let i3 ← relation.HATS
    let i4 ← i3 + j
    let f3 ← Slice.index_usize gamma i4
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) h j
    let h1 := index_mut_back1 f3
    let v := index_mut_back f2
    ok (cont (iter1, { out with lin := v }, h1))

/-- [glaze_lasting::relation::sum_kappa]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_kappa_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : Slice glaze_proof.field.Fp)
  (out : glaze_joined.argument.Sum) (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (glaze_joined.argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, out1, h1) => relation.sum_kappa_loop0.body gamma iter1 out1
      h1)
    (iter, out, h)

/-- [glaze_lasting::relation::sum_kappa]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_kappa_loop1_loop0.body
  (weight : glaze_proof.field.Fp) (first : Std.Usize) (bound : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i1
    let i2 ← lift (IScalar.hcast .U64 bound)
    let i3 ← 2#u64 * i2
    let i4 ← glaze_joined.range.weight i3 i
    let f1 ← glaze_proof.field.Fp.new i4
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f f2
    let v := index_mut_back f3
    ok (cont (iter1, { out with lin := v }))

/-- [glaze_lasting::relation::sum_kappa]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_kappa_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum)
  (weight : glaze_proof.field.Fp) (first : Std.Usize) (bound : Std.I64) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_kappa_loop1_loop0.body weight first
      bound iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum_kappa]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_kappa_loop1.body
  (w : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let weight ←
      if t = 0#usize
      then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) w 0#usize
      else
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) w t
        let i ← 256#usize - t
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) w i
        glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (first, n, bound) ← relation.digits t
    let out1 ←
      relation.sum_kappa_loop1_loop0 { start := 0#usize, «end» := n } out
        weight first bound
    let f ← glaze_proof.field.Fp.from_i64 bound
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let f2 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign out1.target
        f1
    ok (cont (iter1, { out1 with target := f2 }))

/-- [glaze_lasting::relation::sum_kappa]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_kappa_loop1
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum)
  (w : alloc.vec.Vec glaze_proof.field.Fp) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_kappa_loop1.body w iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum_kappa]: loop body 3:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_kappa_loop2.body
  (p : glaze_joined.form.Params) (gamma : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← relation.square p i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i1
    let i2 ← relation.DIGITS
    let i3 ← i2 + i
    let i4 ← i3 - relation.at.HELD
    let f1 ← Slice.index_usize gamma i4
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let (f3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i
    let i5 ← relation.DIGITS
    let i6 ← i5 + i
    let i7 ← i6 - relation.at.HELD
    let f4 ← Slice.index_usize gamma i7
    let f5 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f3 f4
    let v := index_mut_back1 f5
    let v1 := index_mut_back f2
    ok (cont (iter1, { out with lin := v, quad := v1 }))

/-- [glaze_lasting::relation::sum_kappa]: loop 3:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_kappa_loop2
  (iter : core.ops.range.Range Std.Usize) (p : glaze_joined.form.Params)
  (gamma : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_kappa_loop2.body p gamma iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum_kappa]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.sum_kappa
  (p : glaze_joined.form.Params) (gamma : Slice glaze_proof.field.Fp)
  (out : glaze_joined.argument.Sum) :
  Result glaze_joined.argument.Sum
  := do
  let h ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO 256#usize
  let (out1, h1) ←
    relation.sum_kappa_loop0 { start := 0#usize, «end» := 128#usize } gamma out
      h
  let w ← relation.back_from_roots h1
  let out2 ←
    relation.sum_kappa_loop1 { start := 0#usize, «end» := 128#usize } out1 w
  relation.sum_kappa_loop2
    { start := relation.at.HELD, «end» := relation.at.END } p gamma out2

/-- [glaze_lasting::relation::product]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.product
  (p : glaze_joined.form.Params) (entry : Std.Usize) : Result Std.Usize := do
  let i ← relation.PAIRED * p.width
  i + entry

/-- [glaze_lasting::relation::GROUPS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.GROUPS : Array Std.Usize 9#usize :=
  Array.make 9#usize [
    17#usize, 63#usize, 13#usize, 13#usize, 17#usize, 17#usize, 22#usize,
    20#usize, 33#usize
    ]

/-- [glaze_lasting::relation::reach]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.reach
  (numbers : relation.Numbers) (group : Std.Usize) : Result Std.U64 := do
  match group.val with
  | 6 => let i ← lift (IScalar.hcast .U64 numbers.n1)
         2#u64 * i
  | 8 => let i ← lift (IScalar.hcast .U64 numbers.slack)
         2#u64 * i
  | _ =>
    let i ← Array.index_usize relation.GROUPS group
    let i1 ← 1#u64 <<< i
    i1 - 1#u64

/-- [glaze_lasting::relation::first_bit]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.first_bit_loop.body
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some g =>
    let i ← Array.index_usize relation.GROUPS g
    let first1 ← first + i
    ok (cont (iter1, first1))

/-- [glaze_lasting::relation::first_bit]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.first_bit_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, first1) => relation.first_bit_loop.body iter1 first1)
    (iter, first)

/-- [glaze_lasting::relation::first_bit]:
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.first_bit (group : Std.Usize) : Result Std.Usize := do
  relation.first_bit_loop { start := 0#usize, «end» := group } 0#usize

/-- [glaze_lasting::relation::add_range]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.add_range_loop.body
  (numbers : relation.Numbers) (group : Std.Usize) (g : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (on_bits : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done on_bits)
  | some i =>
    let i1 ← relation.first_bit group
    let i2 ← i1 + i
    let (f, index_mut_back) ← Slice.index_mut_usize on_bits i2
    let i3 ← relation.reach numbers group
    let i4 ← glaze_joined.range.weight i3 i
    let f1 ← glaze_proof.field.Fp.new i4
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul g f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let s := index_mut_back f3
    ok (cont (iter1, s))

/-- [glaze_lasting::relation::add_range]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.add_range_loop
  (iter : core.ops.range.Range Std.Usize)
  (on_bits : Slice glaze_proof.field.Fp) (numbers : relation.Numbers)
  (group : Std.Usize) (g : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, on_bits1) => relation.add_range_loop.body numbers group g
      iter1 on_bits1)
    (iter, on_bits)

/-- [glaze_lasting::relation::add_range]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.add_range
  (on_bits : Slice glaze_proof.field.Fp) (numbers : relation.Numbers)
  (group : Std.Usize) (g : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let i ← Array.index_usize relation.GROUPS group
  relation.add_range_loop { start := 0#usize, «end» := i } on_bits numbers
    group g

/-- [glaze_lasting::relation::CUT_BITS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.CUT_BITS : Std.U32 := 20#u32

/-- [glaze_lasting::relation::sum_score]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_score_loop.body
  (p : glaze_joined.form.Params) (g : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← relation.at.KAPPA + j
    let i1 ← relation.product p i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i1
    let f1 ← Slice.index_usize g 0#usize
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let v := index_mut_back f2
    ok (cont (iter1, { out with quad := v }))

/-- [glaze_lasting::relation::sum_score]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_score_loop
  (iter : core.ops.range.Range Std.Usize) (p : glaze_joined.form.Params)
  (g : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_score_loop.body p g iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum_score]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.sum_score
  (p : glaze_joined.form.Params) (st : relation.Statement)
  (g : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum)
  (on_bits : Slice glaze_proof.field.Fp) :
  Result (glaze_joined.argument.Sum × (Slice glaze_proof.field.Fp))
  := do
  let out1 ←
    relation.sum_score_loop { start := 0#usize, «end» := 128#usize } p g out
  let i ← relation.product p relation.at.PAD
  let (f, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) out1.quad i
  let f1 ← Slice.index_usize g 0#usize
  let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
  let (f3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) out1.lin relation.at.N1
  let f4 ← Slice.index_usize g 1#usize
  let f5 ← Slice.index_usize g 0#usize
  let i1 ← 1#u64 <<< relation.CUT_BITS
  let f6 ← glaze_proof.field.Fp.new i1
  let f7 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f5 f6
  let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f7
  let f9 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f3 f8
  let f10 ← Slice.index_usize g 0#usize
  let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f10
  let on_bits1 ← relation.add_range on_bits st.numbers 7#usize f11
  let f12 ← Slice.index_usize g 1#usize
  let f13 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f12
  let on_bits2 ← relation.add_range on_bits1 st.numbers 6#usize f13
  let f14 ← Slice.index_usize g 0#usize
  let i2 ← relation.CUT_BITS - 1#u32
  let i3 ← 1#u64 <<< i2
  let f15 ← glaze_proof.field.Fp.new i3
  let f16 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f14 f15
  let f17 ← Slice.index_usize g 1#usize
  let f18 ← glaze_proof.field.Fp.from_i64 st.numbers.n1
  let f19 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f17 f18
  let f20 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f16 f19
  let f21 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign out1.target
      f20
  let v := index_mut_back1 f9
  let (f22, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v relation.at.E
  let f23 ← Slice.index_usize g 2#usize
  let f24 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f22 f23
  let v1 := index_mut_back f2
  let i4 ← relation.product p relation.at.RADIUS
  let (f25, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v1 i4
  let f26 ← Slice.index_usize g 2#usize
  let f27 ← glaze_proof.field.Fp.from_i64 st.numbers.m0
  let f28 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f26 f27
  let f29 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f25 f28
  let v2 := index_mut_back3 f29
  let (f30, index_mut_back4) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v2 relation.at.RADIUS
  let f31 ← Slice.index_usize g 2#usize
  let f32 ← glaze_proof.field.Fp.from_i64 st.numbers.m1
  let f33 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f31 f32
  let f34 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f30 f33
  let f35 ← Slice.index_usize g 2#usize
  let f36 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f35
  let on_bits3 ← relation.add_range on_bits2 st.numbers 8#usize f36
  let f37 ← Slice.index_usize g 2#usize
  let i5 ← st.numbers.constant - st.numbers.slack
  let f38 ← glaze_proof.field.Fp.from_i64 i5
  let f39 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f38 st.score
  let f40 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f37 f39
  let f41 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f21 f40
  let v3 := index_mut_back2 f24
  let v4 := index_mut_back4 f34
  ok ({ lin := v3, quad := v4, target := f41 }, on_bits3)

/-- [glaze_lasting::relation::add_columns]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.add_columns_loop0_loop0.body
  (a : Std.I32) (b : Std.I32) (row : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    257#usize) × (Array Std.I64 257#usize)) ((Array Std.I64 257#usize) × (Array
    Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Array.index_usize low i
    let i2 ← lift (IScalar.cast .I64 a)
    let i3 ← Slice.index_usize row i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← i2 * i4
    let i6 ← lift (core.num.I64.wrapping_add i1 i5)
    let a1 ← Array.update low i i6
    let i7 ← Array.index_usize high i
    let i8 ← lift (IScalar.cast .I64 b)
    let i9 ← Slice.index_usize row i
    let i10 ← lift (IScalar.cast .I64 i9)
    let i11 ← i8 * i10
    let i12 ← lift (core.num.I64.wrapping_add i7 i11)
    let a2 ← Array.update high i i12
    ok (cont (iter1, a1, a2))

/-- [glaze_lasting::relation::add_columns]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.add_columns_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) (a : Std.I32) (b : Std.I32)
  (row : Slice Std.I16) :
  Result ((Array Std.I64 257#usize) × (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, low1, high1) => relation.add_columns_loop0_loop0.body a b row
      iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting::relation::add_columns]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.add_columns_loop0.body
  (matrix1 : Slice Std.I16) (w : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    257#usize) × (Array Std.I64 257#usize)) ((Array Std.I64 257#usize) × (Array
    Std.I64 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some t =>
    let f ← Slice.index_usize w t
    let x ← glaze_proof.field.Fp.to_u64 f
    let i ← lift (x &&& 4194303#u64)
    let a ← lift (UScalar.hcast .I32 i)
    let i1 ← x >>> 22#i32
    let b ← lift (UScalar.hcast .I32 i1)
    let i2 ← t * glaze_joined.short.DIM
    let i3 ← t + 1#usize
    let i4 ← i3 * glaze_joined.short.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) matrix1 { start := i2, «end» := i4 }
    let (low1, high1) ←
      relation.add_columns_loop0_loop0
        { start := 0#usize, «end» := glaze_joined.short.DIM } low high a b row
    ok (cont (iter1, low1, high1))

/-- [glaze_lasting::relation::add_columns]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.add_columns_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix1 : Slice Std.I16)
  (w : Slice glaze_proof.field.Fp) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) :
  Result ((Array Std.I64 257#usize) × (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, low1, high1) => relation.add_columns_loop0.body matrix1 w
      iter1 low1 high1)
    (iter, low, high)

/-- [glaze_lasting::relation::add_columns]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.add_columns_loop1.body
  (sign1 : glaze_proof.field.Fp) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) (up : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (f, index_mut_back) ← Slice.index_mut_usize out i
    let i1 ← Array.index_usize low i
    let f1 ← glaze_proof.field.Fp.from_i64 i1
    let i2 ← Array.index_usize high i
    let f2 ← glaze_proof.field.Fp.from_i64 i2
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 up
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f3
    let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul sign1 f4
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f5
    let s := index_mut_back f6
    ok (cont (iter1, s))

/-- [glaze_lasting::relation::add_columns]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.add_columns_loop1
  (iter : core.ops.range.Range Std.Usize) (sign1 : glaze_proof.field.Fp)
  (out : Slice glaze_proof.field.Fp) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) (up : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1) => relation.add_columns_loop1.body sign1 low high up
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::add_columns]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.add_columns
  (matrix1 : Slice Std.I16) (w : Slice glaze_proof.field.Fp)
  (sign1 : glaze_proof.field.Fp) (out : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let low := Array.repeat 257#usize 0#i64
  let high := Array.repeat 257#usize 0#i64
  let i := Slice.len w
  let (low1, high1) ←
    relation.add_columns_loop0 { start := 0#usize, «end» := i } matrix1 w low
      high
  let i1 ← 1#u64 <<< 22#i32
  let up ← glaze_proof.field.Fp.new i1
  relation.add_columns_loop1
    { start := 0#usize, «end» := glaze_joined.short.DIM } sign1 out low1 high1
    up

/-- [glaze_lasting::relation::sum_roots]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_roots_loop.body
  (c : Slice glaze_proof.field.Fp) (gamma : Slice glaze_proof.field.Fp)
  (length : glaze_proof.field.Fp) (part : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum)
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp))
    (glaze_joined.argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, h))
  | some j =>
    let i ← relation.at.KAPPA + j
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i
    let f1 ← Slice.index_usize c j
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul length f1
    let i1 ← 255#usize - j
    let f3 ← Slice.index_usize c i1
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f3
    let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add part part
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f5
    let f7 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f6
    let i2 ← relation.at.PHI + j
    let (f8, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i2
    let i3 ← relation.ROOTS
    let i4 ← i3 + j
    let f9 ← Slice.index_usize gamma i4
    let f10 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f8 f9
    let i5 ← relation.ROOTS
    let i6 ← i5 + j
    let f11 ← Slice.index_usize gamma i6
    let f12 ← Slice.index_usize c j
    let f13 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f11 f12
    let f14 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f13 part
    let i7 ← 255#usize - j
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) h i7
    let i8 ← relation.ROOTS
    let i9 ← i8 + j
    let f15 ← Slice.index_usize gamma i9
    let i10 ← 255#usize - j
    let f16 ← Slice.index_usize c i10
    let f17 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f15 f16
    let f18 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f17 part
    let h1 := index_mut_back2 f14
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) h1 j
    let h2 := index_mut_back3 f18
    let v := index_mut_back1 f10
    let v1 := index_mut_back f7
    ok (cont (iter1, { out with lin := v, quad := v1 }, h2))

/-- [glaze_lasting::relation::sum_roots]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_roots_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice glaze_proof.field.Fp)
  (gamma : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum)
  (length : glaze_proof.field.Fp) (part : glaze_proof.field.Fp)
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (glaze_joined.argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, out1, h1) => relation.sum_roots_loop.body c gamma length part
      iter1 out1 h1)
    (iter, out, h)

/-- [glaze_lasting::relation::sum_roots]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.sum_roots
  (st : relation.Statement) (c : Slice glaze_proof.field.Fp)
  (gamma : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum)
  (on_bits : Slice glaze_proof.field.Fp) :
  Result (glaze_joined.argument.Sum × (Slice glaze_proof.field.Fp))
  := do
  let i ← relation.ROOTS
  let i1 ← i - 2#usize
  let length ← Slice.index_usize gamma i1
  let i2 ← relation.ROOTS
  let i3 ← i2 - 1#usize
  let root ← Slice.index_usize gamma i3
  let f ← glaze_proof.field.Fp.new 256#u64
  let part ← glaze_proof.field.Fp.inverse f
  let h ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO 256#usize
  let (out1, h1) ←
    relation.sum_roots_loop { start := 0#usize, «end» := 128#usize } c gamma
      out length part h
  let (f1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) out1.quad relation.at.PAD
  let f2 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f1 length
  let i4 ← st.numbers.b * st.numbers.b
  let f3 ← glaze_proof.field.Fp.from_i64 i4
  let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul length f3
  let f5 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out1.target
      f4
  let (f6, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) out1.lin relation.at.PAD
  let f7 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add root root
  let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f6 f7
  let f9 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub length root
  let on_bits1 ← relation.add_range on_bits st.numbers 4#usize f9
  let f10 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg root
  let on_bits2 ← relation.add_range on_bits1 st.numbers 5#usize f10
  let w ← relation.back_from_roots h1
  let i5 ← relation.LAST_ROW
  let f11 ← Slice.index_usize gamma i5
  let w1 ← alloc.vec.Vec.push w f11
  let v := index_mut_back1 f8
  let (f12, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v relation.at.LAST
  let i6 ← relation.LAST_ROW
  let f13 ← Slice.index_usize gamma i6
  let f14 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f12 f13
  let s := alloc.vec.Vec.deref st.rotation
  let s1 := alloc.vec.Vec.deref w1
  let f15 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg glaze_proof.field.Fp.ONE
  let v1 := index_mut_back2 f14
  let (s2, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_proof.field.Fp) v1
      { start := relation.at.A, «end» := relation.at.BITS }
  let s3 ← relation.add_columns s s1 f15 s2
  let v2 := index_mut_back3 s3
  let v3 := index_mut_back f2
  ok ({ lin := v2, quad := v3, target := f5 }, on_bits2)

/-- [glaze_lasting::relation::back]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.back
  (s : Std.Usize) (shift : Std.U8) : Result glaze_proof.field.Fp := do
  let i ← s + 32#usize
  let i1 ← lift (UScalar.cast .Usize shift)
  let i2 ← i - i1
  let i3 ← i2 % 32#usize
  let i4 ← lift (UScalar.cast .U64 i3)
  glaze_proof.field.Fp.new i4

/-- [glaze_lasting::relation::SHELL]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.SHELL : Std.Usize := 1#usize

/-- [glaze_lasting::relation::NORM]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.NORM : Std.I64 := 4101#i64

/-- [glaze_lasting::relation::sum_shell]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_shell_loop0.body
  (p : glaze_joined.form.Params) (g : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← relation.at.A + i
    let i2 ← relation.square p i1
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i2
    let f1 ← Slice.index_usize g 0#usize
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let v := index_mut_back f2
    ok (cont (iter1, { out with quad := v }))

/-- [glaze_lasting::relation::sum_shell]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_shell_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze_joined.form.Params)
  (g : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_shell_loop0.body p g iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum_shell]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_shell_loop1.body
  (a : Array Std.U8 2#usize) (g : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (on_bits : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done on_bits)
  | some s =>
    let index ←
      if s < 31#usize
      then
        do
        let f ← Slice.index_usize g 3#usize
        let i ← Array.index_usize a 0#usize
        let f1 ← relation.back s i
        glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
      else
        do
        let f ← Slice.index_usize g 4#usize
        let i ← s - 31#usize
        let i1 ← Array.index_usize a 1#usize
        let f1 ← relation.back i i1
        let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
        let f3 ← Slice.index_usize g 2#usize
        glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let f ← Slice.index_usize g 6#usize
    let i ← Array.index_usize glaze.tables.HIGH s
    let i1 ← lift (UScalar.cast .U64 i)
    let f1 ← glaze_proof.field.Fp.new i1
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← Slice.index_usize g 5#usize
    let i2 ← Array.index_usize glaze.tables.LOW s
    let i3 ← lift (UScalar.cast .U64 i2)
    let f4 ← glaze_proof.field.Fp.new i3
    let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let ends ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f5
    let i4 ← relation.first_bit relation.SHELL
    let i5 ← i4 + s
    let (f6, index_mut_back) ← Slice.index_mut_usize on_bits i5
    let f7 ← Slice.index_usize g 1#usize
    let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f7 index
    let f9 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 ends
    let f10 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f6 f9
    let s1 := index_mut_back f10
    ok (cont (iter1, s1))

/-- [glaze_lasting::relation::sum_shell]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_shell_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 2#usize)
  (g : Slice glaze_proof.field.Fp) (on_bits : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, on_bits1) => relation.sum_shell_loop1.body a g iter1 on_bits1)
    (iter, on_bits)

/-- [glaze_lasting::relation::sum_shell]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.sum_shell
  (p : glaze_joined.form.Params) (st : relation.Statement)
  (g : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum)
  (on_bits : Slice glaze_proof.field.Fp) :
  Result (glaze_joined.argument.Sum × (Slice glaze_proof.field.Fp))
  := do
  let out1 ←
    relation.sum_shell_loop0
      { start := 0#usize, «end» := glaze_joined.short.DIM } p g out
  let f ← Slice.index_usize g 0#usize
  let on_bits1 ← relation.add_range on_bits st.numbers 0#usize f
  let f1 ← Slice.index_usize g 0#usize
  let i ← relation.NORM * relation.NORM
  let f2 ← glaze_proof.field.Fp.from_i64 i
  let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
  let f4 ← Slice.index_usize g 1#usize
  let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
  let f6 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out1.target
      f5
  let i1 ← Array.index_usize relation.GROUPS relation.SHELL
  let on_bits2 ←
    relation.sum_shell_loop1 { start := 0#usize, «end» := i1 } st.shifts g
      on_bits1
  let (f7, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) out1.lin relation.at.TOP
  let f8 ← Slice.index_usize g 2#usize
  let f9 ← Slice.index_usize g 3#usize
  let i2 ← Array.index_usize st.shifts 0#usize
  let f10 ← relation.back 31#usize i2
  let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f9 f10
  let f12 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 f11
  let f13 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f7 f12
  let v := index_mut_back f13
  let (f14, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v relation.at.FIRST
  let f15 ← Slice.index_usize g 3#usize
  let f16 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f14 f15
  let i3 ← relation.product p relation.at.SECOND
  let (f17, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) out1.quad i3
  let f18 ← Slice.index_usize g 4#usize
  let f19 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f17 f18
  let v1 := index_mut_back1 f16
  let (f20, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v1 relation.at.RADIUS
  let f21 ← Slice.index_usize g 5#usize
  let f22 ← Slice.index_usize g 6#usize
  let f23 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f21 f22
  let f24 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f20 f23
  let f25 ← Slice.index_usize g 5#usize
  let f26 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f25
  let on_bits3 ← relation.add_range on_bits2 st.numbers 2#usize f26
  let f27 ← Slice.index_usize g 6#usize
  let f28 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f27
  let on_bits4 ← relation.add_range on_bits3 st.numbers 3#usize f28
  let v2 := index_mut_back3 f24
  let v3 := index_mut_back2 f19
  ok ({ lin := v2, quad := v3, target := f6 }, on_bits4)

/-- [glaze_lasting::relation::at::MU]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.at.MU : Std.Usize := 264#usize

/-- [glaze_lasting::relation::sum]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_loop0.body
  (st : relation.Statement) (gamma : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← relation.at.MU + j
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i
    let i1 ← relation.LINKS
    let i2 ← i1 + j
    let f1 ← Slice.index_usize gamma i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let v := index_mut_back f2
    let (f3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v relation.at.E
    let i3 ← relation.LINKS
    let i4 ← i3 + j
    let f4 ← Slice.index_usize gamma i4
    let f5 ← Array.index_usize st.lambda j
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f5
    let f7 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f3 f6
    let i5 ← relation.LINKS
    let i6 ← i5 + j
    let f8 ← Slice.index_usize gamma i6
    let f9 ← Array.index_usize st.link j
    let f10 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f8 f9
    let f11 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out.target
        f10
    let v1 := index_mut_back1 f7
    ok (cont (iter1, { out with lin := v1, target := f11 }))

/-- [glaze_lasting::relation::sum]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_loop0
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (gamma : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_loop0.body st gamma iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_loop1.body
  (v : alloc.vec.Vec Std.I64) (gamma : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_joined.argument.Sum) glaze_joined.argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← relation.at.Y + j
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i
    let i1 ← relation.TESTS
    let i2 ← i1 + j
    let f1 ← Slice.index_usize gamma i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let i3 ← relation.TESTS
    let i4 ← i3 + j
    let f3 ← Slice.index_usize gamma i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
    let f4 ← glaze_proof.field.Fp.from_i64 i5
    let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let f6 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out.target
        f5
    let v1 := index_mut_back f2
    ok (cont (iter1, { out with lin := v1, target := f6 }))

/-- [glaze_lasting::relation::sum]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (gamma : Slice glaze_proof.field.Fp) (out : glaze_joined.argument.Sum) :
  Result glaze_joined.argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_loop1.body v gamma iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sum]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sum_loop2.body
  (v : alloc.vec.Vec Std.U8) (gamma : Slice glaze_proof.field.Fp)
  (p : glaze_joined.form.Params)
  (on_bits : Array glaze_proof.field.Fp 215#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec glaze_proof.field.Fp) (f : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec glaze_proof.field.Fp) ×
    glaze_proof.field.Fp) ((alloc.vec.Vec glaze_proof.field.Fp) ×
    (alloc.vec.Vec glaze_proof.field.Fp) × glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, f))
  | some i =>
    let i1 ← relation.at.BITS + i
    let i2 ← relation.square p i1
    let (f1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 i2
    let f2 ← Slice.index_usize gamma i
    let f3 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f1 f2
    let f4 ← Array.index_usize on_bits i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i4 ← lift (UScalar.cast .U64 i3)
    let f5 ← glaze_proof.field.Fp.new i4
    let flipped ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f5
    let i5 ← relation.at.BITS + i
    let (f6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i5
    let f7 ← Array.index_usize on_bits i
    let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f7 flipped
    let f9 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f8 flipped
    let f10 ← Slice.index_usize gamma i
    let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f9 f10
    let f12 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f6 f11
    let f13 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f flipped
    let v3 := index_mut_back1 f12
    let v4 := index_mut_back f3
    ok (cont (iter1, v3, v4, f13))

/-- [glaze_lasting::relation::sum]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sum_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (gamma : Slice glaze_proof.field.Fp) (p : glaze_joined.form.Params)
  (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec glaze_proof.field.Fp) (f : glaze_proof.field.Fp)
  (on_bits : Array glaze_proof.field.Fp 215#usize) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v3, v4, f1) => relation.sum_loop2.body v gamma p on_bits iter1
      v3 v4 f1)
    (iter, v1, v2, f)

/-- [glaze_lasting::relation::sum]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.sum
  (su : glaze_joined.argument.Setup) (st : relation.Statement)
  (c : Slice glaze_proof.field.Fp) (g : Slice Std.I16) (m : relation.Sent)
  (gamma : Slice glaze_proof.field.Fp) :
  Result glaze_joined.argument.Sum
  := do
  let out ← glaze_joined.argument.Sum.new su
  let on_bits := Array.repeat 215#usize glaze_proof.field.Fp.ZERO
  let i ← relation.NORMED
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp)
      gamma { start := i }
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut on_bits)
  let (out1, s2) ← relation.sum_shell su.p st s out s1
  let on_bits1 := to_slice_mut_back s2
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut on_bits1)
  let (out2, s4) ← relation.sum_roots st c gamma out1 s3
  let i1 ← relation.LAST_ROW
  let i2 ← i1 + 1#usize
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp)
      gamma { start := i2 }
  let on_bits2 := to_slice_mut_back1 s4
  let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut on_bits2)
  let (out3, s7) ← relation.sum_score su.p st s5 out2 s6
  let out4 ← relation.sum_kappa su.p gamma out3
  let on_bits3 := to_slice_mut_back2 s7
  let out5 ←
    relation.sum_loop0 { start := 0#usize, «end» := 4#usize } st gamma out4
  let i3 := alloc.vec.Vec.len m.z
  let out6 ←
    relation.sum_loop1 { start := 0#usize, «end» := i3 } m.z gamma out5
  let i4 ← relation.TESTS
  let i5 ← relation.HATS
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_proof.field.Fp) gamma { start := i4, «end» := i5 }
  let (s9, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_proof.field.Fp) out6.lin
      { start := relation.at.A, «end» := relation.at.BITS }
  let s10 ← relation.add_columns g s8 glaze_proof.field.Fp.ONE s9
  let i6 ← relation.BITS
  let v := index_mut_back s10
  let (v1, v2, f) ←
    relation.sum_loop2 { start := 0#usize, «end» := i6 } m.flips gamma 
      su.p v out6.quad out6.target on_bits3
  let s11 := alloc.vec.Vec.deref v1
  let lin ← relation.placed su.p s11
  let (s12, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) lin
  let s13 := alloc.vec.Vec.deref v3
  let s14 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s12 s13
  let v4 := deref_mut_back s14
  ok { lin := v4, quad := v2, target := f }

/-- [glaze_lasting::relation::CONSTRAINTS]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.CONSTRAINTS : Result Std.Usize := do
  let i ← relation.DIGITS
  let i1 ← i + relation.at.END
  i1 - relation.at.HELD

/-- [glaze_lasting::relation::sums]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.sums_loop.body
  (su : glaze_joined.argument.Setup) (a : Array Std.U8 70#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U64) (n : relation.Numbers)
  (a2 : Array Std.I64 256#usize) (v : alloc.vec.Vec Std.I16)
  (a3 : Array Std.U8 2#usize) (a4 : Array glaze_proof.field.Fp 4#usize)
  (f : glaze_proof.field.Fp) (a5 : Array glaze_proof.field.Fp 4#usize)
  (g : Slice Std.I16) (m : relation.Sent)
  (gamma : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (c : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_joined.argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_joined.argument.Sum)) (alloc.vec.Vec glaze_joined.argument.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s := alloc.vec.Vec.deref c
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) gamma k
    let s1 := alloc.vec.Vec.deref v1
    let s2 ←
      relation.sum su
        {
          context := a,
          binding := a1,
          attempt := i,
          numbers := n,
          c := a2,
          rotation := v,
          shifts := a3,
          lambda := a4,
          score := f,
          link := a5
        } s g m s1
    let out1 ← alloc.vec.Vec.push out s2
    ok (cont (iter1, out1))

/-- [glaze_lasting::relation::sums]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.sums_loop
  (iter : core.ops.range.Range Std.Usize) (su : glaze_joined.argument.Setup)
  (a : Array Std.U8 70#usize) (a1 : Array Std.U8 64#usize) (i : Std.U64)
  (n : relation.Numbers) (a2 : Array Std.I64 256#usize)
  (v : alloc.vec.Vec Std.I16) (a3 : Array Std.U8 2#usize)
  (a4 : Array glaze_proof.field.Fp 4#usize) (f : glaze_proof.field.Fp)
  (a5 : Array glaze_proof.field.Fp 4#usize) (g : Slice Std.I16)
  (m : relation.Sent)
  (gamma : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (c : alloc.vec.Vec glaze_proof.field.Fp)
  (out : alloc.vec.Vec glaze_joined.argument.Sum) :
  Result (alloc.vec.Vec glaze_joined.argument.Sum)
  := do
  loop
    (fun (iter1, out1) => relation.sums_loop.body su a a1 i n a2 v a3 a4 f a5 g
      m gamma c iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::sums]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.sums
  (su : glaze_joined.argument.Setup) (st : relation.Statement)
  (g : Slice Std.I16) (m : relation.Sent) (t : glaze_proof.hash.Transcript) :
  Result (alloc.vec.Vec glaze_joined.argument.Sum)
  := do
  let i ← relation.CONSTRAINTS
  let gamma ← glaze_joined.argument.combinations su t i
  let s ← lift (Array.to_slice st.c)
  let v ← relation.residues s
  let c ← relation.at_roots v
  let i1 := alloc.vec.Vec.len gamma
  let out := alloc.vec.Vec.with_capacity glaze_joined.argument.Sum i1
  let i2 := alloc.vec.Vec.len gamma
  relation.sums_loop { start := 0#usize, «end» := i2 } su st.context 
    st.binding st.attempt st.numbers st.c st.rotation st.shifts st.lambda
    st.score st.link g m gamma c out

/-- [glaze_lasting::relation::{impl core::ops::drop::Drop for glaze_lasting::relation::Sent}::drop]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Sent.Insts.CoreOpsDropDrop.drop
  (self : relation.Sent) : Result relation.Sent := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.leaf
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.salt
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.masked
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) self.z
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.later
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.flips
  ok
    {
      self
        with
        leaf := v, salt := a, masked := v1, z := v2, later := v3, flips := v4
    }

/-- [glaze_lasting::relation::tossed::fixed]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.fixed
  (st : relation.Statement) (c : glaze_joined.argument.Committed)
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (m : relation.Sent) (t : glaze_proof.hash.Transcript) (kept : relation.Trial)
  :
  Result (Option relation.tossed.Fixed)
  := do
  let su ← relation.setup relation.tossed.P
  let i ← relation.tossed.FIRST
  let out ← glaze_joined.argument.Writer.new i
  let (t1, m1) ←
    relation.after_test mask w { m with masked := kept.masked, z := kept.z } t
  let out1 ← relation.write_entries m1 out
  let s := alloc.vec.Vec.deref kept.g
  let sums ← relation.sums su st s m1 t1
  let z ← relation.offsets relation.tossed.P m1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref sums
  let (b, _, out2) ← glaze_joined.argument.front su c s1 s2 t1 out1
  if b
  then
    let v1 ← glaze_joined.argument.Writer.finish out2
    let first ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) first
    let s3 := alloc.vec.Vec.deref v2
    let a ← relation.tossed.string st m1.block s3
    let a1 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
    ok (some { committed := c, context := st.context, first, string := a1 })
  else ok none

/-- [glaze_lasting::relation::linked]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.linked_loop.body
  (st : relation.Statement) (w : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some j =>
    let i ← relation.at.MU + j
    let f ← Slice.index_usize w i
    let f1 ← Array.index_usize st.lambda j
    let f2 ← Slice.index_usize w relation.at.E
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let f5 ← Array.index_usize st.link j
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f5
    let i1 ← glaze_proof.field.Fp.to_u64 f6
    let off1 ← lift (off ||| i1)
    ok (cont (iter1, off1))

/-- [glaze_lasting::relation::linked]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.linked_loop
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (w : Slice glaze_proof.field.Fp) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => relation.linked_loop.body st w iter1 off1)
    (iter, off)

/-- [glaze_lasting::relation::linked]:
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.linked
  (st : relation.Statement) (w : Slice glaze_proof.field.Fp) :
  Result Std.U64
  := do
  relation.linked_loop { start := 0#usize, «end» := 4#usize } st w 0#u64

/-- [glaze_lasting::relation::equal]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.equal (x : Std.I64) (y : Std.I64) : Result Std.I64 := do
  let d ← lift (x ^^^ y)
  let i ← core.num.I64.wrapping_neg d
  let i1 ← lift (d ||| i)
  let i2 ← i1 >>> 63#i32
  let i3 ← core.hint.black_box i2
  let i4 ← lift (~~~ i3)
  ok (i4 &&& 1#i64)

/-- [glaze_lasting::relation::shell]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.shell_loop.body
  (named : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (w : Slice glaze_proof.field.Fp) (low : Std.I64) (high : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × Std.I64 × Std.I64) ((Slice glaze_proof.field.Fp) ×
    Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, low, high))
  | some s =>
    let i ← lift (UScalar.hcast .I64 s)
    let here ← relation.equal i named
    let i1 ← lift (IScalar.hcast .U64 here)
    let f ← glaze_proof.field.Fp.new i1
    let i2 ← relation.first_bit relation.SHELL
    let i3 ← relation.at.BITS + i2
    let i4 ← i3 + s
    let s1 ← Slice.update w i4 f
    let i5 ← Array.index_usize glaze.tables.LOW s
    let i6 ← lift (UScalar.hcast .I64 i5)
    let i7 ← lift (core.num.I64.wrapping_mul here i6)
    let low1 ← lift (core.num.I64.wrapping_add low i7)
    let i8 ← Array.index_usize glaze.tables.HIGH s
    let i9 ← lift (UScalar.hcast .I64 i8)
    let i10 ← lift (core.num.I64.wrapping_mul here i9)
    let high1 ← lift (core.num.I64.wrapping_add high i10)
    ok (cont (iter1, s1, low1, high1))

/-- [glaze_lasting::relation::shell]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.shell_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice glaze_proof.field.Fp)
  (named : Std.I64) (low : Std.I64) (high : Std.I64) :
  Result ((Slice glaze_proof.field.Fp) × Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, w1, low1, high1) => relation.shell_loop.body named iter1 w1
      low1 high1)
    (iter, w, low, high)

/-- [glaze_lasting::relation::shell]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.shell
  (st : relation.Statement) (pre : relation.Pre)
  (w : Slice glaze_proof.field.Fp) :
  Result ((Std.I64 × Std.I64) × (Slice glaze_proof.field.Fp))
  := do
  let i ← Array.index_usize pre.j 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Array.index_usize st.shifts 0#usize
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← i1 + i3
  let first ← lift (i4 &&& 31#i64)
  let i5 ← Array.index_usize pre.j 1#usize
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← Array.index_usize st.shifts 1#usize
  let i8 ← lift (UScalar.hcast .I64 i7)
  let i9 ← i6 + i8
  let second ← lift (i9 &&& 31#i64)
  let top ← relation.equal first 31#i64
  let i10 ← lift (core.num.I64.wrapping_mul top second)
  let named ← lift (core.num.I64.wrapping_add first i10)
  let i11 ← Array.index_usize relation.GROUPS relation.SHELL
  let (w1, low, high) ←
    relation.shell_loop { start := 0#usize, «end» := i11 } w named 0#i64 0#i64
  let i12 ← lift (IScalar.hcast .U64 top)
  let f ← glaze_proof.field.Fp.new i12
  let w2 ← Slice.update w1 relation.at.TOP f
  ok ((low, high), w2)

/-- [glaze_lasting::relation::rotate]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.rotate_loop0_loop0.body
  (rotation : Slice Std.I16) (a : Array Std.I32 257#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← t * glaze_joined.short.DIM
    let i2 ← i1 + i
    let i3 ← Slice.index_usize rotation i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← Array.index_usize a i
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← lift (core.num.I64.wrapping_mul i4 i6)
    let acc1 ← lift (core.num.I64.wrapping_add acc i7)
    ok (cont (iter1, acc1))

/-- [glaze_lasting::relation::rotate]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.rotate_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rotation : Slice Std.I16)
  (a : Array Std.I32 257#usize) (t : Std.Usize) (acc : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, acc1) => relation.rotate_loop0_loop0.body rotation a t iter1
      acc1)
    (iter, acc)

/-- [glaze_lasting::relation::rotate]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.rotate_loop0.body
  (rotation : Slice Std.I16) (a : Array Std.I32 257#usize)
  (iter : core.ops.range.Range Std.Usize)
  (f : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some t =>
    let acc ←
      relation.rotate_loop0_loop0
        { start := 0#usize, «end» := glaze_joined.short.DIM } rotation a t
        0#i64
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) f
    let v1 ← alloc.vec.Vec.push v acc
    let f1 := deref_mut_back v1
    ok (cont (iter1, f1))

/-- [glaze_lasting::relation::rotate]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.rotate_loop0
  (iter : core.ops.range.Range Std.Usize) (rotation : Slice Std.I16)
  (a : Array Std.I32 257#usize) (f : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, f1) => relation.rotate_loop0.body rotation a iter1 f1)
    (iter, f)

/-- [glaze_lasting::relation::rotate]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.rotate
  (rotation : Slice Std.I16) (a : Array Std.I32 257#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  let v := alloc.vec.Vec.with_capacity Std.I64 glaze_joined.short.DIM
  let f ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  relation.rotate_loop0 { start := 0#usize, «end» := glaze_joined.short.DIM }
    rotation a f

/-- [glaze_lasting::relation::entries]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.entries_loop.body
  (pre : relation.Pre) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (relation.Pre × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pre, out))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Array.index_usize pre.a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let f ← glaze_proof.field.Fp.from_i64 i2
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting::relation::entries]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.entries_loop
  (iter : core.ops.range.Range Std.Usize) (pre : relation.Pre)
  (out : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (relation.Pre × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, out1) => relation.entries_loop.body pre iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::entries]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.entries
  (pre : relation.Pre) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp relation.LEAF
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (pre1, out1) ←
    relation.entries_loop { start := 0#usize, «end» := glaze_joined.short.DIM }
      pre out
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out1
  let i ← Array.index_usize pre1.j 0#usize
  let i1 ← lift (UScalar.cast .U64 i)
  let f ← glaze_proof.field.Fp.new i1
  let v2 ← alloc.vec.Vec.push v1 f
  let out2 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out2
  let i2 ← Array.index_usize pre1.j 1#usize
  let i3 ← lift (UScalar.cast .U64 i2)
  let f1 ← glaze_proof.field.Fp.new i3
  let v4 ← alloc.vec.Vec.push v3 f1
  let out3 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out3
  let v6 ← alloc.vec.Vec.push v5 pre1.e
  let out4 := deref_mut_back2 v6
  let (v7, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out4
  let s ← lift (Array.to_slice pre1.mu)
  let v8 ←
    alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
      v7 s
  ok (deref_mut_back3 v8)

/-- [glaze_lasting::relation::witness]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.witness_loop0.body
  (leaf : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) leaf
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
    let i1 ← relation.leaf_entry i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i1
    let v2 := index_mut_back f
    let w1 := deref_mut_back v2
    ok (cont (iter1, w1))

/-- [glaze_lasting::relation::witness]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.witness_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (leaf : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.witness_loop0.body leaf iter1 w1)
    (iter, w)

/-- [glaze_lasting::relation::witness]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.witness_loop1.body
  (a : Array Std.I32 257#usize) (iter : core.ops.range.Range Std.Usize)
  (off : Std.U64) (norm : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.I64)
    (Std.U64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (off, norm))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← 1#i64 <<< 13#i32
    let i4 ← i2 + i3
    let i5 ← i4 >>> 14#i32
    let i6 ← lift (IScalar.hcast .U64 i5)
    let off1 ← lift (off ||| i6)
    let i7 ← Array.index_usize a i
    let i8 ← lift (IScalar.cast .I64 i7)
    let i9 ← Array.index_usize a i
    let i10 ← lift (IScalar.cast .I64 i9)
    let i11 ← lift (core.num.I64.wrapping_mul i8 i10)
    let norm1 ← lift (core.num.I64.wrapping_add norm i11)
    ok (cont (iter1, off1, norm1))

/-- [glaze_lasting::relation::witness]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.witness_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 257#usize)
  (off : Std.U64) (norm : Std.I64) :
  Result (Std.U64 × Std.I64)
  := do
  loop
    (fun (iter1, off1, norm1) => relation.witness_loop1.body a iter1 off1
      norm1)
    (iter, off, norm)

/-- [glaze_lasting::relation::witness]: loop body 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.witness_loop2.body
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (f : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (room : Std.I64) (inner : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, inner))
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i ← Array.index_usize a t
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i1 ← Array.index_usize a1 t
    let i2 ← lift (core.num.I64.wrapping_mul i i1)
    let room1 ← lift (core.num.I64.wrapping_sub room i2)
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i3 ← Array.index_usize a2 t
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) f
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v t
    let i5 ← lift (core.num.I64.wrapping_mul i3 i4)
    let inner1 ← lift (core.num.I64.wrapping_add inner i5)
    ok (cont (iter1, room1, inner1))

/-- [glaze_lasting::relation::witness]: loop 2:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.witness_loop2
  (iter : core.ops.range.Range Std.Usize)
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (f : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (room : Std.I64)
  (inner : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, room1, inner1) => relation.witness_loop2.body kc f iter1 room1
      inner1)
    (iter, room, inner)

/-- [glaze_lasting::relation::witness]: loop body 3:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.witness_loop3.body
  (c : alloc.vec.Vec glaze_proof.field.Fp)
  (phi : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (part : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) c j
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) phi
    let i ← 255#usize - j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i1 ← 255#usize - j
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) c i1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) phi
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 j
    let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f5
    let f7 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 part
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
    let i2 ← relation.at.PHI + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 i2
    let v3 := index_mut_back f7
    let w1 := deref_mut_back v3
    ok (cont (iter1, w1))

/-- [glaze_lasting::relation::witness]: loop 3:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.witness_loop3
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (c : alloc.vec.Vec glaze_proof.field.Fp)
  (phi : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (part : glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.witness_loop3.body c phi part iter1 w1)
    (iter, w)

/-- [glaze_lasting::relation::witness]: loop body 5:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.witness_loop4_loop0.body
  (bits : zeroize.Zeroizing (Array Std.U8 33#usize)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 33#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← glaze_proof.field.Fp.new i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
    let i3 ← relation.first_bit g
    let i4 ← relation.at.BITS + i3
    let i5 ← i4 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i5
    let v1 := index_mut_back f
    let w1 := deref_mut_back v1
    ok (cont (iter1, w1))

/-- [glaze_lasting::relation::witness]: loop 5:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.witness_loop4_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bits : zeroize.Zeroizing (Array Std.U8 33#usize)) (g : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.witness_loop4_loop0.body bits g iter1 w1)
    (iter, w)

/-- [glaze_lasting::relation::witness]: loop body 4:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.witness_loop4.body
  (i : Std.I64) (i1 : Std.I64) (i2 : Std.I64) (i3 : Std.I64) (i4 : Std.I64)
  (i5 : Std.I64) (values : zeroize.Zeroizing (Array Std.I64 9#usize))
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) (off : Std.U64)
  (bits : zeroize.Zeroizing (Array Std.U8 33#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64 × (zeroize.Zeroizing (Array
    Std.U8 33#usize))) ((zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, off))
  | some g =>
    if g != relation.SHELL
    then
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) values
      let i6 ← Array.index_usize a g
      let i7 ←
        relation.reach
          { m0 := i, m1 := i1, b := i2, constant := i3, slack := i4, n1 := i5 }
          g
      let (a1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 33#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) bits
      let i8 ← Array.index_usize relation.GROUPS g
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
          { «end» := i8 }
      let (i9, s1) ← glaze_joined.range.split i6 i7 s
      let off1 ← lift (off ||| i9)
      let i10 ← Array.index_usize relation.GROUPS g
      let a2 := index_mut_back s1
      let bits1 := deref_mut_back a2
      let w1 ←
        relation.witness_loop4_loop0 { start := 0#usize, «end» := i10 } w bits1
          g
      ok (cont (iter1, w1, off1, bits1))
    else ok (cont (iter1, w, off, bits))

/-- [glaze_lasting::relation::witness]: loop 4:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.witness_loop4
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64) (i1 : Std.I64)
  (i2 : Std.I64) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) (off : Std.U64)
  (values : zeroize.Zeroizing (Array Std.I64 9#usize))
  (bits : zeroize.Zeroizing (Array Std.U8 33#usize)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64)
  := do
  loop
    (fun (iter1, w1, off1, bits1) => relation.witness_loop4.body i i1 i2 i3 i4
      i5 values iter1 w1 off1 bits1)
    (iter, w, off, bits)

/-- [glaze_lasting::relation::witness]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.witness
  (st : relation.Statement) (block : relation.Block) (pre : relation.Pre)
  (radius : Std.I64) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64)
  := do
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO relation.at.END
  let w ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (held, s1) ← relation.hold block.kappa s
  let leaf ← relation.entries pre
  let v2 := deref_mut_back1 s1
  let w1 := deref_mut_back v2
  let w2 ←
    relation.witness_loop0 { start := 0#usize, «end» := relation.LEAF } w1 leaf
  let i ← Array.index_usize pre.j 0#usize
  let i1 ← Array.index_usize pre.j 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← i2 >>> 5#i32
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← radius >>> 15#i32
  let i6 ← lift (IScalar.hcast .U64 i5)
  let i7 ← lift (i4 ||| i6)
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w2
  let s2 := alloc.vec.Vec.deref v3
  let i8 ← relation.linked st s2
  let i9 ← lift (i7 ||| i8)
  let off ← lift (i9 ||| held)
  let (off1, norm) ←
    relation.witness_loop1
      { start := 0#usize, «end» := glaze_joined.short.DIM } pre.a off 0#i64
  let (v4, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w2
  let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let ((low, high), s4) ← relation.shell st pre s3
  let z ← relation.whole block.kappa
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) z
  let a1 ← glaze.ring.mul_sparse st.c a
  let kc ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
  let s5 := alloc.vec.Vec.deref st.rotation
  let f ← relation.rotate s5 pre.a
  let room ← st.numbers.b * st.numbers.b
  let v5 := deref_mut_back3 s4
  let w3 := deref_mut_back2 v5
  let (room1, inner) ←
    relation.witness_loop2 { start := 0#usize, «end» := 256#usize } kc f room
      0#i64
  let i10 ← room1 >>> 63#i32
  let i11 ← core.hint.black_box i10
  let i12 ← lift (~~~ i11)
  let i13 ← lift (room1 &&& i12)
  let i14 ← lift (IScalar.hcast .U128 i13)
  let i15 ← glaze.fixed.isqrt i14
  let pad ← lift (UScalar.hcast .I64 i15)
  let i16 ← lift (core.num.I64.wrapping_mul pad pad)
  let x ← lift (core.num.I64.wrapping_sub room1 i16)
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) f
  let i17 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v6
      256#usize
  let i18 ← lift (core.num.I64.wrapping_mul pad i17)
  let inner1 ← lift (core.num.I64.wrapping_add inner i18)
  let i19 ← relation.CUT_BITS - 1#u32
  let i20 ← 1#i64 <<< i19
  let i21 ← lift (core.num.I64.wrapping_add inner1 i20)
  let n1 ← i21 >>> relation.CUT_BITS
  let s6 ← lift (Array.to_slice st.c)
  let v7 ← relation.residues s6
  let c ← relation.at_roots v7
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) f
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)
      v8 { «end» := 256#usize }
  let v9 ← relation.residues s7
  let v10 ← relation.at_roots v9
  let phi ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v10
  let f1 ← glaze_proof.field.Fp.new 256#u64
  let part ← glaze_proof.field.Fp.inverse f1
  let w4 ←
    relation.witness_loop3 { start := 0#usize, «end» := 128#usize } w3 c phi
      part
  let i22 ← lift (radius &&& 32767#i64)
  let r ← glaze_proof.field.Fp.from_i64 i22
  let f2 ← glaze_proof.field.Fp.from_i64 pad
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) f
  let i23 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v11
      256#usize
  let f3 ← glaze_proof.field.Fp.from_i64 i23
  let f4 ← glaze_proof.field.Fp.from_i64 n1
  let (v12, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w4
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v12 relation.at.PAD
  let v13 := index_mut_back f2
  let w5 := deref_mut_back4 v13
  let (v14, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w5
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v14 relation.at.RADIUS
  let v15 := index_mut_back1 r
  let w6 := deref_mut_back5 v15
  let (v16, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w6
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v16 relation.at.LAST
  let v17 := index_mut_back2 f3
  let w7 := deref_mut_back6 v17
  let (v18, deref_mut_back7) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w7
  let (_, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v18 relation.at.N1
  let f5 ← glaze_proof.field.Fp.from_i64 st.numbers.constant
  let f6 ← glaze_proof.field.Fp.from_i64 st.numbers.m0
  let v19 := index_mut_back3 f4
  let w8 := deref_mut_back7 v19
  let v20 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w8
  let f7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v20 relation.at.N1
  let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let f9 ← glaze_proof.field.Fp.from_i64 st.numbers.m1
  let f10 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f9 r
  let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 f10
  let f12 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul r f11
  let proved ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f5 f12
  let v21 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w8
  let f13 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v21 relation.at.E
  let f14 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub st.score f13
  let f15 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f14 proved
  let slack ← glaze_proof.field.Fp.centered f15
  let i24 ← relation.NORM * relation.NORM
  let i25 ← lift (core.num.I64.wrapping_sub i24 norm)
  let i26 ← lift (core.num.I64.wrapping_sub radius low)
  let i27 ← lift (core.num.I64.wrapping_sub high radius)
  let i28 ← lift (core.num.I64.wrapping_add pad pad)
  let i29 ← lift (core.num.I64.wrapping_sub i28 x)
  let i30 ← lift (core.num.I64.wrapping_add n1 st.numbers.n1)
  let i31 ← n1 <<< relation.CUT_BITS
  let i32 ← lift (core.num.I64.wrapping_sub inner1 i31)
  let i33 ← relation.CUT_BITS - 1#u32
  let i34 ← 1#i64 <<< i33
  let i35 ← lift (core.num.I64.wrapping_add i32 i34)
  let i36 ← lift (core.num.I64.wrapping_add slack st.numbers.slack)
  let values ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 9#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 9#usize [ i25, 0#i64, i26, i27, x, i29, i30, i35, i36 ])
  let a2 := Array.repeat 33#usize 0#u8
  let bits ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 33#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  let s8 ← lift (Array.to_slice relation.GROUPS)
  let i37 := Slice.len s8
  relation.witness_loop4 { start := 0#usize, «end» := i37 } st.numbers.m0
    st.numbers.m1 st.numbers.b st.numbers.constant st.numbers.slack
    st.numbers.n1 w8 off1 values bits

/-- [glaze_lasting::relation::MOST_N1]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.MOST_N1 : Std.I64 := 1120700#i64

/-- [glaze_lasting::relation::MOST_B]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.relation.MOST_B : Std.I64 := 45200#i64

/-- [glaze_lasting::relation::well_formed]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.well_formed_loop.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Array.index_usize a i
    let b : Bool ←
      if (-1)#i64 <= i1
      then do
           let i2 ← Array.index_usize a i
           ok (i2 <= 1#i64)
      else ok false
    ok (cont (iter1, ok1 && b))

/-- [glaze_lasting::relation::well_formed]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.well_formed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => relation.well_formed_loop.body a iter1 ok2)
    (iter, ok1)

/-- [glaze_lasting::relation::well_formed]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.well_formed (st : relation.Statement) : Result Bool := do
  let i := alloc.vec.Vec.len st.rotation
  let i1 ← glaze_joined.short.DIM * glaze_joined.short.DIM
  let ok1 : Bool ←
    if i = i1
    then
      do
      let i2 ← Array.index_usize st.shifts 0#usize
      if i2 < 32#u8
      then let i3 ← Array.index_usize st.shifts 1#usize
           ok (i3 < 32#u8)
      else ok false
    else ok false
  let b : Bool ←
    if 0#i64 < st.numbers.m0
    then
      do
      let i2 ← 1#i64 <<< 7#i32
      if st.numbers.m0 < i2
      then
        if 0#i64 <= st.numbers.m1
        then
          let i3 ← 1#i64 <<< 11#i32
          if st.numbers.m1 < i3
          then
            if 0#i64 < st.numbers.b
            then ok (st.numbers.b <= relation.MOST_B)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  let i2 ← 1#i64 <<< 40#i32
  let i3 ← -. i2
  let b1 : Bool ←
    if i3 < st.numbers.constant
    then do
         let i4 ← 1#i64 <<< 40#i32
         ok (st.numbers.constant < i4)
    else ok false
  let b2 : Bool ←
    if 0#i64 < st.numbers.slack
    then
      do
      let i4 ← 1#i64 <<< 32#i32
      if st.numbers.slack < i4
      then
        if 0#i64 < st.numbers.n1
        then ok (st.numbers.n1 <= relation.MOST_N1)
        else ok false
      else ok false
    else ok false
  relation.well_formed_loop { start := 0#usize, «end» := 256#usize } 
    st.c (((ok1 && b) && b1) && b2)

/-- [glaze_lasting::relation::tested]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.tested
  (p : glaze_joined.form.Params) (st : relation.Statement)
  (block : relation.Block) (cap : Slice Std.U8) (pre : relation.Pre)
  (radius : Std.I64) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)) relation.Fail)
  := do
  let b ← relation.well_formed st
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 st.context
        block.context
    if b1
    then ok (core.result.Result.Err relation.Fail.Form)
    else
      let i := Slice.len cap
      let i1 ← glaze_joined.form.Params.cap_bytes p
      if i != i1
      then ok (core.result.Result.Err relation.Fail.Form)
      else
        let (w, off) ← relation.witness st block pre radius
        let b2 ← ct.open core.core.marker.CopyBool (off != 0#u64)
        if b2
        then ok (core.result.Result.Err relation.Fail.Witness)
        else ok (core.result.Result.Ok w)
  else ok (core.result.Result.Err relation.Fail.Form)

/-- [glaze_lasting::relation::draws]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.draws
  (st : relation.Statement) (block : relation.Block) (fresh : Slice Std.U8) :
  Result glaze.draw.Draw
  := do
  let s ← lift (Array.to_slice block.context)
  let a ← lift (core.num.U64.to_le_bytes st.attempt)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice block.seed)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, fresh ]))
  glaze.draw.Draw.new (Rust.toStr "glaze-lasting/trials") s3

/-- [glaze_lasting::relation::trials]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.trials_loop0_loop0.body
  (mask : Slice glaze_proof.field.Fp)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (masked : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some j =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 j
    let f ← glaze_proof.field.Fp.from_i64 i
    let i1 ← relation.at.Y + j
    let f1 ← Slice.index_usize mask i1
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let v2 ← alloc.vec.Vec.push v f2
    let masked1 := deref_mut_back v2
    ok (cont (iter1, masked1))

/-- [glaze_lasting::relation::trials]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.trials_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (masked : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, masked1) => relation.trials_loop0_loop0.body mask y iter1
      masked1)
    (iter, masked)

/-- [glaze_lasting::relation::trials]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.trials_loop0.body
  (t : glaze_proof.hash.Transcript) (mask : Slice glaze_proof.field.Fp)
  (a : Array Std.I32 257#usize) (rounder : glaze.normal.Rounder)
  (rows : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw)
    ((Option relation.Trial) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (none, d))
  | some _ =>
    let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 rows
    let y ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 rows
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (d1, s1) ← glaze_joined.short.mask relation.TEST d rounder s
    let v3 := alloc.vec.Vec.with_capacity glaze_proof.field.Fp rows
    let masked ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v3
    let v4 := deref_mut_back1 s1
    let y1 := deref_mut_back v4
    let masked1 ←
      relation.trials_loop0_loop0 { start := 0#usize, «end» := rows } mask y1
        masked
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s2 := alloc.vec.Vec.deref v5
    let (_, s3) ← relation.with_mask t s2
    let (v6, _) ← glaze_joined.short.matrix relation.TEST s3
    let g ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes)) v6
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) g
    let s4 := alloc.vec.Vec.deref v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y1
    let s5 := alloc.vec.Vec.deref v8
    let (v9, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v9)
    let s7 ← glaze_joined.short.respond s4 a s5 s6
    let v10 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y1
    let s8 := alloc.vec.Vec.deref v10
    let v11 := deref_mut_back3 s7
    let z1 := deref_mut_back2 v11
    let v12 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z1
    let s9 := alloc.vec.Vec.deref v12
    let (b, d2) ← glaze_joined.short.keep relation.TEST d1 s8 s9
    if b
    then
      let v13 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I16.Insts.ZeroizeDefaultIsZeroes)) g
      let s10 := alloc.vec.Vec.deref v13
      ct.open_slice core.marker.CopyI16 s10
      let v14 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I16.Insts.ZeroizeDefaultIsZeroes)) g
      let s11 := alloc.vec.Vec.deref v14
      let v15 ← alloc.slice.Slice.to_vec core.clone.CloneI16 s11
      let v16 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked1
      let s12 := alloc.vec.Vec.deref v16
      let v17 ←
        alloc.slice.Slice.to_vec glaze_proof.field.Fp.Insts.CoreCloneClone s12
      let v18 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) z1
      let s13 := alloc.vec.Vec.deref v18
      let v19 ← alloc.slice.Slice.to_vec core.clone.CloneI64 s13
      ok (done (some { g := v15, masked := v17, z := v19 }, d2))
    else ok (cont (iter1, d2))

/-- [glaze_lasting::relation::trials]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.trials_loop0
  (iter : core.ops.range.Range Std.Usize) (t : glaze_proof.hash.Transcript)
  (mask : Slice glaze_proof.field.Fp) (a : Array Std.I32 257#usize)
  (d : glaze.draw.Draw) (rounder : glaze.normal.Rounder) (rows : Std.Usize) :
  Result ((Option relation.Trial) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, d1) => relation.trials_loop0.body t mask a rounder rows iter1
      d1)
    (iter, d)

/-- [glaze_lasting::relation::trials]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.trials
  (t : glaze_proof.hash.Transcript) (mask : Slice glaze_proof.field.Fp)
  (a : Array Std.I32 257#usize) (d : glaze.draw.Draw) :
  Result ((Option relation.Trial) × glaze.draw.Draw)
  := do
  let rounder ← glaze.normal.Rounder.new
  let i ← glaze_joined.short.TRIALS
  relation.trials_loop0 { start := 0#usize, «end» := i } t mask a d rounder
    relation.TEST.rows

/-- [glaze_lasting::relation::open_leaf]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.open_leaf_loop.body
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (leaf : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaf)
  | some i =>
    let i1 ← relation.leaf_entry i
    let f ← Slice.index_usize w i1
    let i2 ← relation.leaf_entry i
    let f1 ← Slice.index_usize mask i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let leaf1 ← alloc.vec.Vec.push leaf f2
    ok (cont (iter1, leaf1))

/-- [glaze_lasting::relation::open_leaf]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.open_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (leaf : alloc.vec.Vec glaze_proof.field.Fp)
  :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, leaf1) => relation.open_leaf_loop.body mask w iter1 leaf1)
    (iter, leaf)

/-- [glaze_lasting::relation::open_leaf]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.open_leaf
  (p : glaze_joined.form.Params) (b : relation.Block)
  (c : glaze_joined.argument.Committed) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (salt : Array Std.U8 32#usize) :
  Result relation.Sent
  := do
  let leaf := alloc.vec.Vec.with_capacity glaze_proof.field.Fp relation.LEAF
  let leaf1 ←
    relation.open_leaf_loop { start := 0#usize, «end» := relation.LEAF } mask w
      leaf
  let a ← glaze_joined.argument.Committed.root c
  let root ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
  let s ← glaze_joined.argument.Committed.test c
  let test ←
    alloc.slice.Slice.to_vec glaze_proof.field.Fp.Insts.CoreCloneClone s
  let s1 := alloc.vec.Vec.deref test
  ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s1
  let s2 ← lift (Array.to_slice b.context)
  let s3 := alloc.vec.Vec.deref test
  let block ← glaze_joined.argument.digest p s2 root s3
  let later := alloc.vec.Vec.with_capacity glaze_proof.field.Fp relation.LATER
  let i ← relation.BITS
  let flips := alloc.vec.Vec.with_capacity Std.U8 i
  ok
    {
      root,
      test,
      block,
      leaf := leaf1,
      salt,
      masked := (alloc.vec.Vec.new glaze_proof.field.Fp),
      z := (alloc.vec.Vec.new Std.I64),
      later,
      flips
    }

/-- [glaze_lasting::relation::opening]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.opening_loop0.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U8 i1)
    let bytes1 ← alloc.vec.Vec.push bytes i2
    ok (cont (iter1, bytes1))

/-- [glaze_lasting::relation::opening]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.opening_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => relation.opening_loop0.body a iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting::relation::opening]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.opening_loop1.body
  (v : alloc.vec.Vec Std.I16) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) v i
    let i2 ← lift (IScalar.hcast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [glaze_lasting::relation::opening]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.opening_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I16)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => relation.opening_loop1.body v iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting::relation::opening]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.opening
  (st : relation.Statement) (m : relation.Sent) :
  Result glaze_proof.hash.Transcript
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 112#u8, 114#u8, 111#u8, 111#u8,
        102#u8
        ]))
  let t ← glaze_proof.hash.Transcript.new s
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 120#u8, 116#u8
        ]))
  let s2 ← lift (Array.to_slice st.context)
  let t1 ← glaze_proof.hash.Transcript.absorb t s1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 98#u8, 108#u8, 111#u8, 99#u8, 107#u8 ]))
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) m.block
      { «end» := relation.PLAIN.digest }
  let t2 ← glaze_proof.hash.Transcript.absorb t1 s3 s4
  let s5 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        98#u8, 105#u8, 110#u8, 100#u8, 105#u8, 110#u8, 103#u8
        ]))
  let s6 ← lift (Array.to_slice st.binding)
  let t3 ← glaze_proof.hash.Transcript.absorb t2 s5 s6
  let s7 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        97#u8, 116#u8, 116#u8, 101#u8, 109#u8, 112#u8, 116#u8
        ]))
  let t4 ← glaze_proof.hash.Transcript.absorb_number t3 s7 st.attempt
  let s8 ←
    lift (Array.to_slice (Array.make 3#usize [ 114#u8, 111#u8, 119#u8 ]))
  let s9 ←
    lift (Array.to_slice
      (Array.make 6#usize [
        st.numbers.m0, st.numbers.m1, st.numbers.b, st.numbers.constant,
        st.numbers.slack, st.numbers.n1
        ]))
  let v ← relation.residues s9
  let s10 := alloc.vec.Vec.deref v
  let t5 ← glaze_proof.hash.Transcript.absorb_fps t4 s8 s10
  let i ← 2#usize * glaze_joined.short.DIM
  let i1 ← i * glaze_joined.short.DIM
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i1
  let bytes1 ←
    relation.opening_loop0 { start := 0#usize, «end» := 256#usize } st.c bytes
  let s11 ←
    lift (Array.to_slice
      (Array.make 9#usize [
        99#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8
        ]))
  let s12 := alloc.vec.Vec.deref bytes1
  let t6 ← glaze_proof.hash.Transcript.absorb t5 s11 s12
  let bytes2 ← alloc.vec.Vec.clear Global bytes1
  let i2 ← glaze_joined.short.DIM * glaze_joined.short.DIM
  let bytes3 ←
    relation.opening_loop1 { start := 0#usize, «end» := i2 } st.rotation bytes2
  let s13 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        114#u8, 111#u8, 116#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8
        ]))
  let s14 := alloc.vec.Vec.deref bytes3
  let t7 ← glaze_proof.hash.Transcript.absorb t6 s13 s14
  let s15 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 115#u8, 104#u8, 105#u8, 102#u8, 116#u8, 115#u8 ]))
  let s16 ← lift (Array.to_slice st.shifts)
  let t8 ← glaze_proof.hash.Transcript.absorb t7 s15 s16
  let s17 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 108#u8, 97#u8, 109#u8, 98#u8, 100#u8, 97#u8 ]))
  let s18 ← lift (Array.to_slice st.lambda)
  let t9 ← glaze_proof.hash.Transcript.absorb_fps t8 s17 s18
  let s19 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 99#u8, 111#u8, 114#u8, 101#u8 ]))
  let s20 ← lift (Array.to_slice (Array.make 1#usize [ st.score ]))
  let t10 ← glaze_proof.hash.Transcript.absorb_fps t9 s19 s20
  let s21 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 105#u8, 110#u8, 107#u8 ]))
  let s22 ← lift (Array.to_slice st.link)
  let t11 ← glaze_proof.hash.Transcript.absorb_fps t10 s21 s22
  let s23 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 101#u8, 97#u8, 102#u8 ]))
  let s24 := alloc.vec.Vec.deref m.leaf
  let t12 ← glaze_proof.hash.Transcript.absorb_fps t11 s23 s24
  let s25 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 97#u8, 108#u8, 116#u8 ]))
  let s26 ← lift (Array.to_slice m.salt)
  glaze_proof.hash.Transcript.absorb t12 s25 s26

/-- [glaze_lasting::relation::salt]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.salt
  (block : relation.Block) (attempt : Std.U64) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8,
        45#u8, 115#u8, 97#u8, 108#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice block.context)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← lift (Array.to_slice block.seed)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let a ← lift (core.num.U64.to_le_bytes attempt)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let a1 ← mldsa.keccak.Xof.digest32 x3
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1

/-- [glaze_lasting::relation::tossed::fix]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.fix
  (st : relation.Statement) (block : relation.Block) (cap : Slice Std.U8)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (pre : relation.Pre)
  (radius : Std.I64) (fresh : Slice Std.U8) :
  Result (core.result.Result relation.tossed.Fixed relation.Fail)
  := do
  let r ← relation.tested relation.tossed.P st block cap pre radius
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice block.context)
    let coins ← glaze_joined.argument.coins s block.seed
    let (mask, coins1) ← relation.committed relation.tossed.P block coins
    let s1 ← relation.setup relation.tossed.P
    let s2 ← lift (Array.to_slice block.context)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
    let s3 := alloc.vec.Vec.deref v
    let z ← relation.placed relation.tossed.P s3
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
    let s4 := alloc.vec.Vec.deref v1
    let (c, _) ← glaze_joined.argument.reopen_under s1 s2 s4 coins1 cap gamma
    let r1 ← core.option.Option.ok_or c relation.Fail.Form
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
      let s5 := alloc.vec.Vec.deref v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) val
      let s6 := alloc.vec.Vec.deref v3
      let z1 ← relation.salt block st.attempt
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let m ← relation.open_leaf relation.tossed.P block val1 s5 s6 a
      let t ← relation.opening st m
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
      let s7 := alloc.vec.Vec.deref v4
      let d ← relation.draws st block fresh
      let (o, _) ← relation.trials t s7 pre.a d
      let r2 ← core.option.Option.ok_or o relation.Fail.Tries
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v5 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
        let s8 := alloc.vec.Vec.deref v5
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) val
        let s9 := alloc.vec.Vec.deref v6
        let o1 ← relation.tossed.fixed st val1 s8 s9 m t val2
        core.option.Option.ok_or o1 relation.Fail.Tries
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          relation.tossed.Fixed (core.convert.FromSame relation.Fail) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        relation.tossed.Fixed (core.convert.FromSame relation.Fail) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      relation.tossed.Fixed (core.convert.FromSame relation.Fail) residual

/-- [glaze_lasting::relation::FRONT]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.FRONT : Result Std.Usize := do
  let i ← glaze_joined.form.Params.fixed_bits relation.PLAIN
  let i1 ← relation.SENT
  let i2 ← i + i1
  core.num.Usize.div_ceil i2 8#usize

/-- [glaze_lasting::relation::most]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.most (p : glaze_joined.form.Params) : Result Std.Usize := do
  let front ←
    if p.width = relation.PLAIN.width
    then relation.FRONT
    else
      do
      let i ← relation.tossed.FIRST
      let i1 ← relation.tossed.SECOND
      i + i1
  let i ← glaze_joined.form.Params.most_nodes p
  let i1 ← i * p.digest
  front + i1

/-- [glaze_lasting::relation::tossed::{glaze_lasting::relation::tossed::Fixed}::open]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.Fixed.open
  (self : relation.tossed.Fixed) (positions : Array Std.Usize 11#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← relation.most relation.tossed.P
  let i1 ← relation.tossed.FIRST
  let i2 ← i - i1
  let w ← glaze_joined.argument.Writer.new i2
  let s ← glaze_joined.argument.Committed.test self.committed
  let w1 ← glaze_joined.argument.Writer.fps w s
  let s1 ← relation.setup relation.tossed.P
  let s2 ← lift (Array.to_slice self.context)
  let s3 ← lift (Array.to_slice positions)
  let w2 ← glaze_joined.argument.back s1 s2 self.committed s3 w1
  let i3 ← relation.most relation.tossed.P
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.first
  let s4 := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
  let v1 ← glaze_joined.argument.Writer.finish w2
  let s5 := alloc.vec.Vec.deref v1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
  let s6 := alloc.vec.Vec.deref out2
  ct.open_slice core.marker.CopyU8 s6
  ok out2

/-- [glaze_lasting::relation::read_entries]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.read_entries_loop0.body
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.pack.Reader × (alloc.vec.Vec Std.I64)) ((Slice Std.U8) ×
    Std.Usize × Bool × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, r.ok, z))
  | some j =>
    let (i, r1) ← glaze_proof.pack.Reader.bits r relation.TEST.z_bits
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← relation.TEST.z_bits - 1#u32
    let i3 ← 1#i64 <<< i2
    let moved ← i1 - i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) z
        j
    let z1 := index_mut_back moved
    ok (cont (iter1, r1, z1))

/-- [glaze_lasting::relation::read_entries]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.read_entries_loop0
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (z : alloc.vec.Vec Std.I64) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, r1, z1) => relation.read_entries_loop0.body iter1 r1 z1)
    (iter, r, z)

/-- [glaze_lasting::relation::read_entries]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.read_entries_loop1.body
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (flips : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.pack.Reader × (alloc.vec.Vec Std.U8)) ((Slice Std.U8) ×
    Std.Usize × Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, r.ok, flips))
  | some _ =>
    let (i, r1) ← glaze_proof.pack.Reader.bits r 1#u32
    let i1 ← lift (UScalar.cast .U8 i)
    let flips1 ← alloc.vec.Vec.push flips i1
    ok (cont (iter1, r1, flips1))

/-- [glaze_lasting::relation::read_entries]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.read_entries_loop1
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (flips : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, r1, flips1) => relation.read_entries_loop1.body iter1 r1
      flips1)
    (iter, r, flips)

/-- [glaze_lasting::relation::read_entries]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.read_entries
  (p : glaze_joined.form.Params) (context : Slice Std.U8)
  (root : Array Std.U8 64#usize) (test : alloc.vec.Vec glaze_proof.field.Fp)
  (r : glaze_proof.pack.Reader) :
  Result (relation.Sent × glaze_proof.pack.Reader)
  := do
  let s := alloc.vec.Vec.deref test
  let block ← glaze_joined.argument.digest p context root s
  let (leaf, r1) ← glaze_proof.pack.Reader.fps r relation.LEAF
  let salt := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
  let (v, r2) ← glaze_proof.pack.Reader.bytes r1 32#usize
  let s2 := alloc.vec.Vec.deref v
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  let (masked, r3) ← glaze_proof.pack.Reader.fps r2 relation.TEST.rows
  let z ← alloc.vec.from_elem core.clone.CloneI64 0#i64 relation.TEST.rows
  let i := alloc.vec.Vec.len z
  let salt1 := to_slice_mut_back s3
  let (s4, i1, b, z1) ←
    relation.read_entries_loop0 { start := 0#usize, «end» := i } r3 z
  let (later, r4) ←
    glaze_proof.pack.Reader.fps { b := s4, «at» := i1, ok := b } relation.LATER
  let i2 ← relation.BITS
  let flips := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 ← relation.BITS
  let (s5, i4, b1, flips1) ←
    relation.read_entries_loop1 { start := 0#usize, «end» := i3 } r4 flips
  ok
    ({
       root,
       test,
       block,
       leaf,
       salt := salt1,
       masked,
       z := z1,
       later,
       flips := flips1
     }, { b := s5, «at» := i4, ok := b1 })

/-- [glaze_lasting::relation::leaf_digest]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.leaf_digest
  (p : glaze_joined.form.Params) (context : Slice Std.U8) (attempt : Std.U64)
  (salt : Array Std.U8 32#usize) (values : Slice glaze_proof.field.Fp) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let h ← glaze_proof.hash.Hasher.with_context s context p.digest
  let x ← glaze_proof.hash.Hasher.start h
  let a ← lift (core.num.U64.to_le_bytes attempt)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s1
  let s2 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.absorb x1 s2
  let x3 ← glaze_proof.hash.absorb_elements x2 values
  glaze_proof.hash.Hasher.end h x3

/-- [glaze_lasting::relation::tossed::verify]:
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
def _root_.glaze_lasting.relation.tossed.verify
  (st : relation.Statement) (root : Array Std.U8 64#usize)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (positions : Array Std.Usize 11#usize) (proof : Slice Std.U8) :
  Result (Option (relation.Opened × (Array Std.U8 64#usize)))
  := do
  let b ← relation.well_formed st
  if b
  then
    let i := Slice.len proof
    let i1 ← relation.tossed.FIRST
    if i < i1
    then ok none
    else
      let i2 ← relation.tossed.FIRST
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) proof
          { «end» := i2 }
      let r ← glaze_proof.pack.Reader.new s
      let i3 ← relation.tossed.FIRST
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) proof
          { start := i3 }
      let r1 ← glaze_proof.pack.Reader.new s1
      let i4 ← glaze_joined.form.Params.test_length relation.tossed.P
      let i5 ← relation.tossed.P.tests * i4
      let (test, second) ← glaze_proof.pack.Reader.fps r1 i5
      let s2 ← lift (Array.to_slice st.context)
      let (m, first) ← relation.read_entries relation.tossed.P s2 root test r
      let s3 := alloc.vec.Vec.deref m.z
      let b1 ← glaze_joined.short.bounded relation.TEST s3
      if b1
      then
        let su ← relation.setup relation.tossed.P
        let t ← relation.opening st m
        let s4 := alloc.vec.Vec.deref m.masked
        let (t1, s5) ← relation.with_mask t s4
        let (g, _) ← glaze_joined.short.matrix relation.TEST s5
        let t2 ← relation.absorb_later t1 m
        let s6 := alloc.vec.Vec.deref g
        let sums ← relation.sums su st s6 m t2
        let z ← relation.offsets relation.tossed.P m
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
        let s7 := alloc.vec.Vec.deref v
        let s8 := alloc.vec.Vec.deref sums
        let (o, _, first1) ←
          glaze_joined.argument.check_front su s7 s8 t2 first
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s9 ← lift (Array.to_slice st.context)
          let s10 := alloc.vec.Vec.deref m.test
          let s11 ← lift (Array.to_slice positions)
          let (o1, second1) ←
            glaze_joined.argument.check_back su s9 root s10 gamma val s11
              second
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (b2, _) ← glaze_proof.pack.Reader.end first1
            if b2
            then
              let (b3, _) ← glaze_proof.pack.Reader.end second1
              if b3
              then
                let s12 ← lift (Array.to_slice st.context)
                let s13 := alloc.vec.Vec.deref m.leaf
                let leaf ←
                  relation.leaf_digest relation.tossed.P s12 st.attempt 
                    m.salt s13
                let i6 ← relation.tossed.FIRST
                let s14 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) proof
                    { «end» := i6 }
                let a ← relation.tossed.string st m.block s14
                ok (some ({ block := m.block, leaf }, a))
              else ok none
            else ok none
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (relation.Opened × (Array Std.U8 64#usize)) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (relation.Opened × (Array Std.U8 64#usize)) residual
      else ok none
  else ok none

/-- [glaze_lasting::relation::WIPE]
    Source: 'glaze/lasting/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.relation.WIPE : Result Std.Usize := 1#usize <<< 16#i32

/-- [glaze_lasting::relation::{impl core::clone::Clone for glaze_lasting::relation::Numbers}::clone]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Numbers.Insts.CoreCloneClone.clone
  (self : relation.Numbers) : Result relation.Numbers := do
  ok self

/-- Trait implementation: [glaze_lasting::relation::{impl core::clone::Clone for glaze_lasting::relation::Numbers}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Numbers.Insts.CoreCloneClone : core.clone.Clone relation.Numbers
  := {
  clone := relation.Numbers.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::relation::{impl core::marker::Copy for glaze_lasting::relation::Numbers}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Numbers.Insts.CoreMarkerCopy : core.marker.Copy relation.Numbers
  := {
  cloneInst := relation.Numbers.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting::relation::{impl core::marker::StructuralPartialEq for glaze_lasting::relation::Numbers}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Numbers.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq relation.Numbers := {
}

/-- [glaze_lasting::relation::{impl core::cmp::PartialEq<glaze_lasting::relation::Numbers> for glaze_lasting::relation::Numbers}::eq]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
  (self : relation.Numbers) (other : relation.Numbers) : Result Bool := do
  if self.m0 = other.m0
  then
    if self.m1 = other.m1
    then
      if self.b = other.b
      then
        if self.constant = other.constant
        then
          if self.slack = other.slack
          then ok (self.n1 = other.n1)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_lasting::relation::{impl core::cmp::PartialEq<glaze_lasting::relation::Numbers> for glaze_lasting::relation::Numbers}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
impl_def relation.Numbers.Insts.CoreCmpPartialEqNumbers : core.cmp.PartialEq
  relation.Numbers relation.Numbers := {
  eq := relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
  ne := core.cmp.PartialEq.ne.trait_default
    relation.Numbers.Insts.CoreCmpPartialEqNumbers
}

/-- [glaze_lasting::relation::{impl core::cmp::Eq for glaze_lasting::relation::Numbers}::assert_fields_are_eq]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Numbers.Insts.CoreCmpEq.assert_fields_are_eq
  (self : relation.Numbers) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting::relation::{impl core::cmp::Eq for glaze_lasting::relation::Numbers}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Numbers.Insts.CoreCmpEq : core.cmp.Eq relation.Numbers := {
  partialEqInst := relation.Numbers.Insts.CoreCmpPartialEqNumbers
  assert_fields_are_eq := relation.Numbers.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting::relation::{impl core::ops::drop::Drop for glaze_lasting::relation::Block}::drop]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Block.Insts.CoreOpsDropDrop.drop
  (self : relation.Block) : Result relation.Block := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.kappa
  ok { self with seed := a, kappa := a1 }

/-- Trait implementation: [glaze_lasting::relation::{impl core::ops::drop::Drop for glaze_lasting::relation::Block}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Block.Insts.CoreOpsDropDrop : core.ops.drop.Drop relation.Block
  := {
  drop := relation.Block.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting::relation::{impl core::ops::drop::Drop for glaze_lasting::relation::Pre}::drop]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Pre.Insts.CoreOpsDropDrop.drop
  (self : relation.Pre) : Result relation.Pre := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.a
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.j
  let f ←
    zeroize.Zeroize.Blanket.zeroize
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes self.e
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mu
  ok { a, j := a1, e := f, mu := a2 }

/-- Trait implementation: [glaze_lasting::relation::{impl core::ops::drop::Drop for glaze_lasting::relation::Pre}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Pre.Insts.CoreOpsDropDrop : core.ops.drop.Drop relation.Pre := {
  drop := relation.Pre.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting::relation::{impl core::clone::Clone for glaze_lasting::relation::Fail}::clone]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Fail.Insts.CoreCloneClone.clone
  (self : relation.Fail) : Result relation.Fail := do
  ok self

/-- Trait implementation: [glaze_lasting::relation::{impl core::clone::Clone for glaze_lasting::relation::Fail}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Fail.Insts.CoreCloneClone : core.clone.Clone relation.Fail := {
  clone := relation.Fail.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::relation::{impl core::marker::Copy for glaze_lasting::relation::Fail}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Fail.Insts.CoreMarkerCopy : core.marker.Copy relation.Fail := {
  cloneInst := relation.Fail.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting::relation::{impl core::marker::StructuralPartialEq for glaze_lasting::relation::Fail}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Fail.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq relation.Fail := {
}

/-- [glaze_lasting::relation::{impl core::cmp::PartialEq<glaze_lasting::relation::Fail> for glaze_lasting::relation::Fail}::eq]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Fail.Insts.CoreCmpPartialEqFail.eq
  (self : relation.Fail) (other : relation.Fail) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_lasting::relation::{impl core::cmp::PartialEq<glaze_lasting::relation::Fail> for glaze_lasting::relation::Fail}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
impl_def relation.Fail.Insts.CoreCmpPartialEqFail : core.cmp.PartialEq
  relation.Fail relation.Fail := {
  eq := relation.Fail.Insts.CoreCmpPartialEqFail.eq
  ne := core.cmp.PartialEq.ne.trait_default
    relation.Fail.Insts.CoreCmpPartialEqFail
}

/-- [glaze_lasting::relation::{impl core::cmp::Eq for glaze_lasting::relation::Fail}::assert_fields_are_eq]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Fail.Insts.CoreCmpEq.assert_fields_are_eq
  (self : relation.Fail) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting::relation::{impl core::cmp::Eq for glaze_lasting::relation::Fail}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Fail.Insts.CoreCmpEq : core.cmp.Eq relation.Fail := {
  partialEqInst := relation.Fail.Insts.CoreCmpPartialEqFail
  assert_fields_are_eq := relation.Fail.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting::relation::{impl core::clone::Clone for glaze_lasting::relation::Opened}::clone]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Opened.Insts.CoreCloneClone.clone
  (self : relation.Opened) : Result relation.Opened := do
  ok self

/-- Trait implementation: [glaze_lasting::relation::{impl core::clone::Clone for glaze_lasting::relation::Opened}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Opened.Insts.CoreCloneClone : core.clone.Clone relation.Opened
  := {
  clone := relation.Opened.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::relation::{impl core::marker::Copy for glaze_lasting::relation::Opened}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Opened.Insts.CoreMarkerCopy : core.marker.Copy relation.Opened
  := {
  cloneInst := relation.Opened.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting::relation::{impl core::marker::StructuralPartialEq for glaze_lasting::relation::Opened}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Opened.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq relation.Opened := {
}

/-- [glaze_lasting::relation::{impl core::cmp::PartialEq<glaze_lasting::relation::Opened> for glaze_lasting::relation::Opened}::eq]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Opened.Insts.CoreCmpPartialEqOpened.eq
  (self : relation.Opened) (other : relation.Opened) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.block
      other.block
  if b
  then
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.leaf
      other.leaf
  else ok false

/-- Trait implementation: [glaze_lasting::relation::{impl core::cmp::PartialEq<glaze_lasting::relation::Opened> for glaze_lasting::relation::Opened}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
impl_def relation.Opened.Insts.CoreCmpPartialEqOpened : core.cmp.PartialEq
  relation.Opened relation.Opened := {
  eq := relation.Opened.Insts.CoreCmpPartialEqOpened.eq
  ne := core.cmp.PartialEq.ne.trait_default
    relation.Opened.Insts.CoreCmpPartialEqOpened
}

/-- [glaze_lasting::relation::{impl core::cmp::Eq for glaze_lasting::relation::Opened}::assert_fields_are_eq]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.Opened.Insts.CoreCmpEq.assert_fields_are_eq
  (self : relation.Opened) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting::relation::{impl core::cmp::Eq for glaze_lasting::relation::Opened}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Opened.Insts.CoreCmpEq : core.cmp.Eq relation.Opened := {
  partialEqInst := relation.Opened.Insts.CoreCmpPartialEqOpened
  assert_fields_are_eq := relation.Opened.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting::relation::in_range]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.in_range (kappa : Array Std.I32 128#usize) : Result Bool := do
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO relation.at.END
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let (s, _) ← lift (alloc.vec.Vec.deref_mut v1)
  let (i, _) ← relation.hold kappa s
  ct.open core.core.marker.CopyBool (i = 0#u64)

/-- [glaze_lasting::relation::commit]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.commit
  (block : relation.Block) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice block.context)
  let coins ← glaze_joined.argument.coins s block.seed
  let (z, coins1) ← relation.committed relation.PLAIN block coins
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let v1 ← relation.placed relation.PLAIN s1
  let s2 ← relation.setup relation.PLAIN
  let s3 ← lift (Array.to_slice block.context)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let s4 := alloc.vec.Vec.deref v2
  let (p, _) ← glaze_joined.argument.commit s2 s3 s4 coins1
  ok p

/-- [glaze_lasting::relation::leaves]: loop body 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.leaves_loop0_loop0.body
  (mask : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
    let i1 ← relation.leaf_entry i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i1
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f f1
    let v2 := index_mut_back f2
    let values1 := deref_mut_back v2
    ok (cont (iter1, values1))

/-- [glaze_lasting::relation::leaves]: loop 1:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.leaves_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mask : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, values1) => relation.leaves_loop0_loop0.body mask iter1
      values1)
    (iter, values)

/-- [glaze_lasting::relation::leaves]: loop body 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.relation.leaves_loop0.body
  (p : glaze_joined.form.Params) (a : Array Std.U8 70#usize)
  (a1 : Array Std.U8 32#usize) (a2 : Array Std.I32 128#usize) (first : Std.U64)
  (pre : Slice relation.Pre)
  (mask : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let p1 ← Slice.index_usize pre k
    let values ← relation.entries p1
    let values1 ←
      relation.leaves_loop0_loop0 { start := 0#usize, «end» := relation.LEAF }
        mask values
    let i ← lift (UScalar.cast .U64 k)
    let attempt ← lift (core.num.U64.wrapping_add first i)
    let s ← lift (Array.to_slice a)
    let z ← relation.salt { context := a, seed := a1, kappa := a2 } attempt
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values1
    let s1 := alloc.vec.Vec.deref v
    let a4 ← relation.leaf_digest p s attempt a3 s1
    let out1 ← alloc.vec.Vec.push out a4
    ok (cont (iter1, out1))

/-- [glaze_lasting::relation::leaves]: loop 0:
    Source: 'glaze/lasting/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting.relation.leaves_loop0
  (iter : core.ops.range.Range Std.Usize) (p : glaze_joined.form.Params)
  (a : Array Std.U8 70#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array Std.I32 128#usize) (first : Std.U64) (pre : Slice relation.Pre)
  (mask : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => relation.leaves_loop0.body p a a1 a2 first pre mask
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::relation::leaves]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.leaves
  (p : glaze_joined.form.Params) (block : relation.Block) (first : Std.U64)
  (pre : Slice relation.Pre) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice block.context)
  let s1 ← glaze_joined.argument.coins s block.seed
  let (mask, _) ← relation.committed p block s1
  let i := Slice.len pre
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len pre
  relation.leaves_loop0 { start := 0#usize, «end» := i1 } p block.context
    block.seed block.kappa first pre mask out

/-- Trait implementation: [glaze_lasting::relation::{impl core::ops::drop::Drop for glaze_lasting::relation::Sent}]
    Source: 'glaze/lasting/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting.relation.Sent.Insts.CoreOpsDropDrop : core.ops.drop.Drop relation.Sent := {
  drop := relation.Sent.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting::relation::conclude]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.conclude
  (su : glaze_joined.argument.Setup) (st : relation.Statement)
  (c : glaze_joined.argument.Committed) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (m : relation.Sent)
  (t : glaze_proof.hash.Transcript) (kept : relation.Trial) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) relation.Fail)
  := do
  let (t1, m1) ←
    relation.after_test mask w { m with masked := kept.masked, z := kept.z } t
  let i ← relation.most relation.PLAIN
  let out ← glaze_joined.argument.Writer.new i
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) m1.root
      { «end» := su.p.digest }
  let out1 ← glaze_joined.argument.Writer.bytes out s
  let s1 := alloc.vec.Vec.deref m1.test
  let out2 ← glaze_joined.argument.Writer.fps out1 s1
  let out3 ← relation.write_entries m1 out2
  let s2 := alloc.vec.Vec.deref kept.g
  let sums ← relation.sums su st s2 m1 t1
  let s3 ← lift (Array.to_slice st.context)
  let z ← relation.offsets su.p m1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  let s5 := alloc.vec.Vec.deref sums
  let (b, out4) ← glaze_joined.argument.finish su s3 c s4 s5 t1 out3
  if b
  then
    let v1 ← glaze_joined.argument.Writer.finish out4
    ok (core.result.Result.Ok v1)
  else ok (core.result.Result.Err relation.Fail.Tries)

/-- [glaze_lasting::relation::prove]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.prove
  (st : relation.Statement) (block : relation.Block) (cap : Slice Std.U8)
  (pre : relation.Pre) (radius : Std.I64) (fresh : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) relation.Fail)
  := do
  let r ← relation.tested relation.PLAIN st block cap pre radius
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let su ← relation.setup relation.PLAIN
    let s ← lift (Array.to_slice block.context)
    let coins ← glaze_joined.argument.coins s block.seed
    let (mask, coins1) ← relation.committed relation.PLAIN block coins
    let s1 ← lift (Array.to_slice block.context)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
    let s2 := alloc.vec.Vec.deref v
    let z ← relation.placed relation.PLAIN s2
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
    let s3 := alloc.vec.Vec.deref v1
    let (c, _) ← glaze_joined.argument.reopen su s1 s3 coins1 cap
    let r1 ← core.option.Option.ok_or c relation.Fail.Form
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
      let s4 := alloc.vec.Vec.deref v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) val
      let s5 := alloc.vec.Vec.deref v3
      let z1 ← relation.salt block st.attempt
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let m ← relation.open_leaf relation.PLAIN block val1 s4 s5 a
      let t ← relation.opening st m
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
      let s6 := alloc.vec.Vec.deref v4
      let d ← relation.draws st block fresh
      let (o, _) ← relation.trials t s6 pre.a d
      let r2 ← core.option.Option.ok_or o relation.Fail.Tries
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v5 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
        let s7 := alloc.vec.Vec.deref v5
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) val
        let s8 := alloc.vec.Vec.deref v6
        relation.conclude su st val1 s7 s8 m t val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame relation.Fail) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame relation.Fail) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame relation.Fail) residual

/-- [glaze_lasting::relation::read]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.read
  (context : Slice Std.U8) (r : glaze_proof.pack.Reader) :
  Result (relation.Sent × glaze_proof.pack.Reader)
  := do
  let (root, r1) ← glaze_proof.pack.Reader.digest r relation.PLAIN.digest
  let i ← glaze_joined.form.Params.test_length relation.PLAIN
  let i1 ← relation.PLAIN.tests * i
  let (test, r2) ← glaze_proof.pack.Reader.fps r1 i1
  relation.read_entries relation.PLAIN context root test r2

/-- [glaze_lasting::relation::accept]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.accept
  (su : glaze_joined.argument.Setup) (st : relation.Statement)
  (m : relation.Sent) (t : glaze_proof.hash.Transcript) (g : Slice Std.I16)
  (r : glaze_proof.pack.Reader) :
  Result ((Option relation.Opened) × glaze_proof.pack.Reader)
  := do
  let t1 ← relation.absorb_later t m
  let sums ← relation.sums su st g m t1
  let s ← lift (Array.to_slice st.context)
  let s1 := alloc.vec.Vec.deref m.test
  let z ← relation.offsets su.p m
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v
  let s3 := alloc.vec.Vec.deref sums
  let (o, r1) ← glaze_joined.argument.check su s m.root s1 s2 s3 t1 r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (b, r2) ← glaze_proof.pack.Reader.end r1
    if b
    then
      let s4 ← lift (Array.to_slice st.context)
      let s5 := alloc.vec.Vec.deref m.leaf
      let a ← relation.leaf_digest su.p s4 st.attempt m.salt s5
      ok (some { block := m.block, leaf := a }, r2)
    else ok (none, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        relation.Opened residual
    ok (o1, r1)

/-- [glaze_lasting::relation::verify]:
    Source: 'glaze/lasting/src/relation.rs' -/
def _root_.glaze_lasting.relation.verify
  (st : relation.Statement) (proof : Slice Std.U8) :
  Result (Option relation.Opened)
  := do
  let b ← relation.well_formed st
  if b
  then
    let i := Slice.len proof
    let i1 ← relation.most relation.PLAIN
    if i > i1
    then ok none
    else
      let r ← glaze_proof.pack.Reader.new proof
      let s ← lift (Array.to_slice st.context)
      let (m, r1) ← relation.read s r
      let s1 := alloc.vec.Vec.deref m.z
      let b1 ← glaze_joined.short.bounded relation.TEST s1
      if b1
      then
        let t ← relation.opening st m
        let s2 := alloc.vec.Vec.deref m.masked
        let (t1, s3) ← relation.with_mask t s2
        let s4 ← relation.setup relation.PLAIN
        let (v, _) ← glaze_joined.short.matrix relation.TEST s3
        let s5 := alloc.vec.Vec.deref v
        let (o, _) ← relation.accept s4 st m t1 s5 r1
        ok o
      else ok none
  else ok none

end glaze_lasting
