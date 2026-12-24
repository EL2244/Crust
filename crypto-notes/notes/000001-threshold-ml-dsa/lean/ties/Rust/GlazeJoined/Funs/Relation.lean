-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.GlazeJoined.Funs.Argument
import Rust.GlazeJoined.Funs.Form
import Rust.GlazeJoined.Funs.GlazeProofSrcPoly
import Rust.GlazeJoined.Funs.Range
import Rust.GlazeJoined.Funs.Short
import Rust.GlazeJoined.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::relation::whole]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.whole_loop.body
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

/-- [glaze_joined::relation::whole]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.whole_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I32 128#usize)
  (out : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => relation.whole_loop.body kappa iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::whole]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.whole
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

/-- [glaze_joined::relation::residues]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.residues_loop.body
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

/-- [glaze_joined::relation::residues]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.residues_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1) => relation.residues_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::residues]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.residues
  (x : Slice Std.I64) : Result (alloc.vec.Vec glaze_proof.field.Fp) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
  let i1 := Slice.len x
  relation.residues_loop { start := 0#usize, «end» := i1 } x out

/-- [glaze_joined::relation::at_roots]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.at_roots_loop.body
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

/-- [glaze_joined::relation::at_roots]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.at_roots_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (psi : glaze_proof.field.Fp)
  (x : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1, x1) => relation.at_roots_loop.body psi iter1 v1 x1)
    (iter, v, x)

/-- [glaze_joined::relation::at_roots]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.at_roots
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

/-- [glaze_joined::relation::kappa_hat]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.kappa_hat
  (kappa : Array Std.I32 128#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let z ← relation.whole kappa
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a ()
  let v ← relation.residues s
  let v1 ← relation.at_roots v
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket
    glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [glaze_joined::relation::back_from_roots]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.back_from_roots_loop.body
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

/-- [glaze_joined::relation::back_from_roots]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.back_from_roots_loop
  (iter : core.ops.range.Range Std.Usize)
  (h : alloc.vec.Vec glaze_proof.field.Fp) (psi : glaze_proof.field.Fp)
  (x : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, h1, x1) => relation.back_from_roots_loop.body psi iter1 h1 x1)
    (iter, h, x)

/-- [glaze_joined::relation::back_from_roots]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.back_from_roots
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

/-- [glaze_joined::relation::LEAF]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.LEAF : Std.Usize := 267#usize

/-- [glaze_joined::relation::NORM]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.NORM : Std.I64 := 4101#i64

/-- [glaze_joined::relation::CUT_BITS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.CUT_BITS : Std.U32 := 20#u32

/-- [glaze_joined::relation::MOST_B]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.MOST_B : Std.I64 := 45200#i64

/-- [glaze_joined::relation::MOST_N1]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.MOST_N1 : Std.I64 := 1120700#i64

/-- [glaze_joined::relation::at::KAPPA]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.KAPPA : Std.Usize := 0#usize

/-- [glaze_joined::relation::at::NU]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.NU : Std.Usize := 128#usize

/-- [glaze_joined::relation::at::PAD]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.PAD : Std.Usize := 132#usize

/-- [glaze_joined::relation::at::RADIUS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.RADIUS : Std.Usize := 133#usize

/-- [glaze_joined::relation::at::SECOND]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.SECOND : Std.Usize := 134#usize

/-- [glaze_joined::relation::at::PHI]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.PHI : Std.Usize := 136#usize

/-- [glaze_joined::relation::at::E]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.E : Std.Usize := 264#usize

/-- [glaze_joined::relation::at::LAST]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.LAST : Std.Usize := 268#usize

/-- [glaze_joined::relation::at::N1]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.N1 : Std.Usize := 269#usize

/-- [glaze_joined::relation::at::TOP]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.TOP : Std.Usize := 270#usize

/-- [glaze_joined::relation::at::FIRST]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.FIRST : Std.Usize := 271#usize

/-- [glaze_joined::relation::at::A]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.A : Std.Usize := 272#usize

/-- [glaze_joined::relation::at::MU]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.MU : Std.Usize := 529#usize

/-- [glaze_joined::relation::at::Y]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.at.Y : Std.Usize := 533#usize

/-- [glaze_joined::relation::bits_at]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.bits_at (l : form.Layout) : Result Std.Usize := do
  relation.at.Y + l.test.rows

/-- [glaze_joined::relation::end]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.end (l : form.Layout) : Result Std.Usize := do
  l.block.rows * l.block.width

/-- [glaze_joined::relation::GROUPS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.relation.GROUPS : Array Std.Usize 9#usize :=
  Array.make 9#usize [
    17#usize, 63#usize, 13#usize, 13#usize, 17#usize, 17#usize, 22#usize,
    20#usize, 33#usize
    ]

/-- [glaze_joined::relation::BITS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.BITS : Std.Usize := 215#usize

/-- [glaze_joined::relation::SHELL]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.SHELL : Std.Usize := 1#usize

/-- [glaze_joined::relation::LATER]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.LATER : Std.Usize := 133#usize

/-- [glaze_joined::relation::NORMED]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.relation.NORMED : Std.Usize := relation.BITS

/-- [glaze_joined::relation::ROOTS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.relation.ROOTS : Result Std.Usize := relation.NORMED + 9#usize

/-- [glaze_joined::relation::LAST_ROW]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.relation.LAST_ROW : Result Std.Usize := do
  let i ← relation.ROOTS
  i + 128#usize

/-- [glaze_joined::relation::LINKS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.relation.LINKS : Result Std.Usize := do
  let i ← relation.LAST_ROW
  i + 4#usize

/-- [glaze_joined::relation::TIES]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.relation.TIES : Result Std.Usize := do let i ← relation.LINKS
                                                               i + 4#usize

/-- [glaze_joined::relation::TESTS]
    Source: 'glaze/joined/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.relation.TESTS : Result Std.Usize := do let i ← relation.TIES
                                                                i + 4#usize

/-- [glaze_joined::relation::constraints]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.constraints (l : form.Layout) : Result Std.Usize := do
  let i ← relation.TESTS
  i + l.test.rows

/-- [glaze_joined::relation::setup]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.setup_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some r =>
    let pairs1 ← alloc.vec.Vec.push pairs (r, r)
    ok (cont (iter1, pairs1))

/-- [glaze_joined::relation::setup]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.setup_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => relation.setup_loop0.body iter1 pairs1)
    (iter, pairs)

/-- [glaze_joined::relation::setup]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.setup_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some r =>
    let i ← r + 8#usize
    let pairs1 ← alloc.vec.Vec.push pairs (r, i)
    ok (cont (iter1, pairs1))

/-- [glaze_joined::relation::setup]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.setup_loop1
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => relation.setup_loop1.body iter1 pairs1)
    (iter, pairs)

/-- [glaze_joined::relation::setup]: loop body 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.setup_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize) (p : form.Params)
  (t : form.Test) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some r =>
    let i9 ← relation.at.MU - 1#usize
    let i10 ← i9 / i1
    if r <= i10
    then let pairs1 ← alloc.vec.Vec.push pairs (r, r)
         ok (cont (iter1, pairs1))
    else
      let i11 ←
        relation.bits_at
          {
            block :=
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
              },
            key := p,
            test := t
          }
      let i12 ← i11 / i1
      if r >= i12
      then
        let pairs1 ← alloc.vec.Vec.push pairs (r, r)
        ok (cont (iter1, pairs1))
      else ok (cont (iter1, pairs))

/-- [glaze_joined::relation::setup]: loop 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.setup_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (p : form.Params) (t : form.Test)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => relation.setup_loop2.body i i1 i2 i3 i4 i5 i6 i7 i8
      a p t iter1 pairs1)
    (iter, pairs)

/-- [glaze_joined::relation::setup]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.setup (l : form.Layout) : Result argument.Setup := do
  let pairs := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) 46#usize
  let pairs1 ←
    relation.setup_loop0 { start := 0#usize, «end» := 8#usize } pairs
  let pairs2 ←
    relation.setup_loop1 { start := 0#usize, «end» := 8#usize } pairs1
  let pairs3 ←
    relation.setup_loop2 { start := 16#usize, «end» := l.block.rows }
      l.block.digest l.block.width l.block.rows l.block.layers l.block.points
      l.block.combinations l.block.log_leaves l.block.positions l.block.tests
      l.block.work l.key l.test pairs2
  argument.Setup.new l.block pairs3

/-- [glaze_joined::relation::square]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.square
  (l : form.Layout) (place1 : Std.Usize) : Result Std.Usize := do
  let i ← relation.bits_at l
  let i1 ← i / l.block.width
  let i2 ← relation.at.MU - 1#usize
  let i3 ← i2 / l.block.width
  let i4 ← i1 - i3
  let skipped ← i4 - 1#usize
  if place1 < relation.at.MU
  then ok place1
  else let i5 ← skipped * l.block.width
       place1 - i5

/-- [glaze_joined::relation::product]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.product (place1 : Std.Usize) : Result Std.Usize := do
  relation.at.PHI + place1

/-- [glaze_joined::relation::leaf_place]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.leaf_place (i : Std.Usize) : Result Std.Usize := do
  if 0#usize <= i
  then
    if i < 257#usize
    then relation.at.A + i
    else
      match i.val with
      | 257 => ok relation.at.FIRST
      | 258 => ok relation.at.SECOND
      | _ =>
        if 259#usize <= i
        then
          if i < 263#usize
          then let i1 ← relation.at.E + i
               i1 - 259#usize
          else let i1 ← relation.at.MU + i
               i1 - 263#usize
        else let i1 ← relation.at.MU + i
             i1 - 263#usize
  else
    match i.val with
    | 257 => ok relation.at.FIRST
    | 258 => ok relation.at.SECOND
    | _ =>
      if 259#usize <= i
      then
        if i < 263#usize
        then let i1 ← relation.at.E + i
             i1 - 259#usize
        else let i1 ← relation.at.MU + i
             i1 - 263#usize
      else let i1 ← relation.at.MU + i
           i1 - 263#usize

/-- [glaze_joined::relation::later_place]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.later_place (i : Std.Usize) : Result Std.Usize := do
  if i < 128#usize
  then relation.at.PHI + i
  else
    let i1 ← i - 128#usize
    Array.index_usize
      (Array.make 5#usize [
        relation.at.PAD, relation.at.RADIUS, relation.at.LAST, relation.at.N1,
        relation.at.TOP
        ]) i1

/-- [glaze_joined::relation::first_bit]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.first_bit_loop.body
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

/-- [glaze_joined::relation::first_bit]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.first_bit_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, first1) => relation.first_bit_loop.body iter1 first1)
    (iter, first)

/-- [glaze_joined::relation::first_bit]:
    Source: 'glaze/joined/src/relation.rs' -/
@[reducible]
def _root_.glaze_joined.relation.first_bit (group : Std.Usize) : Result Std.Usize := do
  relation.first_bit_loop { start := 0#usize, «end» := group } 0#usize

/-- [glaze_joined::relation::reach]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.reach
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

/-- [glaze_joined::relation::committed]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.committed_loop.body
  (bits : Std.Usize) (bytes : zeroize.Zeroizing (Array Std.U8 27#usize))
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
  | some place1 =>
    if place1 >= bits
    then
      let i ← bits + relation.BITS
      if place1 < i
      then
        let i1 ← place1 - bits
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 27#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) bytes
        let i2 ← i1 / 8#usize
        let i3 ← Array.index_usize a i2
        let i4 ← i1 % 8#usize
        let i5 ← i3 >>> i4
        let i6 ← lift (i5 &&& 1#u8)
        let i7 ← lift (UScalar.cast .U64 i6)
        let f ← glaze_proof.field.Fp.new i7
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) v1 place1
        let v2 := index_mut_back f
        let v3 := deref_mut_back v2
        ok (cont (iter1, coins, v3))
      else
        let (f, coins1) ← glaze_proof.hash.sample_fp coins
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) v1 place1
        let v2 := index_mut_back f
        let v3 := deref_mut_back v2
        ok (cont (iter1, coins1, v3))
    else
      let (f, coins1) ← glaze_proof.hash.sample_fp coins
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) v1 place1
      let v2 := index_mut_back f
      let v3 := deref_mut_back v2
      ok (cont (iter1, coins1, v3))

/-- [glaze_joined::relation::committed]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.committed_loop
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bits : Std.Usize) (bytes : zeroize.Zeroizing (Array Std.U8 27#usize)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, v1) => relation.committed_loop.body bits bytes iter1
      coins1 v1)
    (iter, coins, v)

/-- [glaze_joined::relation::committed]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.committed
  (block : relation.Block) (coins : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  let i ← relation.end block.layout
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let v1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let bits ← relation.bits_at block.layout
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
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) v2 { «end» := 128#usize }
  let z ← relation.kappa_hat block.kappa
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) v3 { «end» := 128#usize }
  let s4 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s2 s3
  let v4 := index_mut_back1 s4
  let v5 := deref_mut_back1 v4
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v5
  let (s5, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_proof.field.Fp) v6
      { start := relation.at.NU, «end» := relation.at.PAD }
  let s6 ← lift (Array.to_slice block.nu)
  let s7 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s5 s6
  let v7 := index_mut_back2 s7
  let v8 := deref_mut_back2 v7
  let v9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v8
  let i1 := alloc.vec.Vec.len v9
  let a2 := index_mut_back s1
  let bytes1 := deref_mut_back a2
  relation.committed_loop { start := relation.at.PAD, «end» := i1 } coins1 v8
    bits bytes1

/-- [glaze_joined::relation::commit]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.commit
  (block : relation.Block) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice block.context)
  let coins ← argument.coins s block.seed
  let (v, coins1) ← relation.committed block coins
  let s1 ← relation.setup block.layout
  let s2 ← lift (Array.to_slice block.context)
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let s3 := alloc.vec.Vec.deref v1
  let (p, _) ← argument.commit s1 s2 s3 coins1
  ok p

/-- [glaze_joined::relation::entries]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.entries_loop.body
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

/-- [glaze_joined::relation::entries]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.entries_loop
  (iter : core.ops.range.Range Std.Usize) (pre : relation.Pre)
  (out : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (relation.Pre × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, out1) => relation.entries_loop.body pre iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::entries]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.entries
  (pre : relation.Pre) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp relation.LEAF
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (pre1, out1) ←
    relation.entries_loop { start := 0#usize, «end» := short.DIM } pre out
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
  let s ← lift (Array.to_slice pre1.e)
  let v6 ←
    alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
      v5 s
  let out4 := deref_mut_back2 v6
  let (v7, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) out4
  let s1 ← lift (Array.to_slice pre1.mu)
  let v8 ←
    alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
      v7 s1
  ok (deref_mut_back3 v8)

/-- [glaze_joined::relation::salt]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.salt
  (block : relation.Block) (attempt : Std.U64) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8, 45#u8,
        115#u8, 97#u8, 108#u8, 116#u8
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

/-- [glaze_joined::relation::leaf_digest]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.leaf_digest
  (l : form.Layout) (context : Slice Std.U8) (attempt : Std.U64)
  (salt : Array Std.U8 32#usize) (values : Slice glaze_proof.field.Fp) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let h ← glaze_proof.hash.Hasher.with_context s context l.block.digest
  let x ← glaze_proof.hash.Hasher.start h
  let a ← lift (core.num.U64.to_le_bytes attempt)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s1
  let s2 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.absorb x1 s2
  let x3 ← glaze_proof.hash.absorb_elements x2 values
  glaze_proof.hash.Hasher.end h x3

/-- [glaze_joined::relation::leaves]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.leaves_loop0_loop0.body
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
    let i1 ← relation.leaf_place i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i1
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f f1
    let v2 := index_mut_back f2
    let values1 := deref_mut_back v2
    ok (cont (iter1, values1))

/-- [glaze_joined::relation::leaves]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.leaves_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (mask : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, values1) => relation.leaves_loop0_loop0.body mask iter1
      values1)
    (iter, values)

/-- [glaze_joined::relation::leaves]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.leaves_loop0.body
  (l : form.Layout) (a : Array Std.U8 70#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array Std.I32 128#usize) (a3 : Array glaze_proof.field.Fp 4#usize)
  (first : Std.U64) (pre : Slice relation.Pre)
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
    let p ← Slice.index_usize pre k
    let values ← relation.entries p
    let values1 ←
      relation.leaves_loop0_loop0 { start := 0#usize, «end» := relation.LEAF }
        mask values
    let i ← lift (UScalar.cast .U64 k)
    let attempt ← first + i
    let s ← lift (Array.to_slice a)
    let z ←
      relation.salt
        { layout := l, context := a, seed := a1, kappa := a2, nu := a3 }
        attempt
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values1
    let s1 := alloc.vec.Vec.deref v
    let a5 ← relation.leaf_digest l s attempt a4 s1
    let out1 ← alloc.vec.Vec.push out a5
    ok (cont (iter1, out1))

/-- [glaze_joined::relation::leaves]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.leaves_loop0
  (iter : core.ops.range.Range Std.Usize) (l : form.Layout)
  (a : Array Std.U8 70#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array Std.I32 128#usize) (a3 : Array glaze_proof.field.Fp 4#usize)
  (first : Std.U64) (pre : Slice relation.Pre)
  (mask : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => relation.leaves_loop0.body l a a1 a2 a3 first pre
      mask iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::leaves]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.leaves
  (block : relation.Block) (first : Std.U64) (pre : Slice relation.Pre) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice block.context)
  let s1 ← argument.coins s block.seed
  let (mask, _) ← relation.committed block s1
  let i := Slice.len pre
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len pre
  relation.leaves_loop0 { start := 0#usize, «end» := i1 } block.layout
    block.context block.seed block.kappa block.nu first pre mask out

/-- [glaze_joined::relation::well_formed]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.well_formed_loop.body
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

/-- [glaze_joined::relation::well_formed]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.well_formed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => relation.well_formed_loop.body a iter1 ok2)
    (iter, ok1)

/-- [glaze_joined::relation::well_formed]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.well_formed (st : relation.Statement) : Result Bool := do
  let i := alloc.vec.Vec.len st.rotation
  let i1 ← short.DIM * short.DIM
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

/-- [glaze_joined::relation::equal]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.equal (x : Std.I64) (y : Std.I64) : Result Std.I64 := do
  let d ← lift (x ^^^ y)
  let i ← core.num.I64.wrapping_neg d
  let i1 ← lift (d ||| i)
  let i2 ← i1 >>> 63#i32
  let i3 ← core.hint.black_box i2
  let i4 ← lift (~~~ i3)
  ok (i4 &&& 1#i64)

/-- [glaze_joined::relation::rotate]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.rotate_loop0_loop0.body
  (rotation1 : Slice Std.I16) (a : Array Std.I32 257#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← t * short.DIM
    let i2 ← i1 + i
    let i3 ← Slice.index_usize rotation1 i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← Array.index_usize a i
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← lift (core.num.I64.wrapping_mul i4 i6)
    let acc1 ← lift (core.num.I64.wrapping_add acc i7)
    ok (cont (iter1, acc1))

/-- [glaze_joined::relation::rotate]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.rotate_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rotation1 : Slice Std.I16)
  (a : Array Std.I32 257#usize) (t : Std.Usize) (acc : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, acc1) => relation.rotate_loop0_loop0.body rotation1 a t iter1
      acc1)
    (iter, acc)

/-- [glaze_joined::relation::rotate]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.rotate_loop0.body
  (rotation1 : Slice Std.I16) (a : Array Std.I32 257#usize)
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
      relation.rotate_loop0_loop0 { start := 0#usize, «end» := short.DIM }
        rotation1 a t 0#i64
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) f
    let v1 ← alloc.vec.Vec.push v acc
    let f1 := deref_mut_back v1
    ok (cont (iter1, f1))

/-- [glaze_joined::relation::rotate]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.rotate_loop0
  (iter : core.ops.range.Range Std.Usize) (rotation1 : Slice Std.I16)
  (a : Array Std.I32 257#usize) (f : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, f1) => relation.rotate_loop0.body rotation1 a iter1 f1)
    (iter, f)

/-- [glaze_joined::relation::rotate]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.rotate
  (rotation1 : Slice Std.I16) (a : Array Std.I32 257#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  let v := alloc.vec.Vec.with_capacity Std.I64 short.DIM
  let f ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  relation.rotate_loop0 { start := 0#usize, «end» := short.DIM } rotation1 a f

/-- [glaze_joined::relation::shell]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.shell_loop.body
  (named : Std.I64) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let i3 ← bits + i2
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

/-- [glaze_joined::relation::shell]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.shell_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice glaze_proof.field.Fp)
  (named : Std.I64) (low : Std.I64) (high : Std.I64) (bits : Std.Usize) :
  Result ((Slice glaze_proof.field.Fp) × Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, w1, low1, high1) => relation.shell_loop.body named bits iter1
      w1 low1 high1)
    (iter, w, low, high)

/-- [glaze_joined::relation::shell]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.shell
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
  let bits ← relation.bits_at st.numbers.layout
  let i11 ← Array.index_usize relation.GROUPS relation.SHELL
  let (w1, low, high) ←
    relation.shell_loop { start := 0#usize, «end» := i11 } w named 0#i64 0#i64
      bits
  let i12 ← lift (IScalar.hcast .U64 top)
  let f ← glaze_proof.field.Fp.new i12
  let w2 ← Slice.update w1 relation.at.TOP f
  ok ((low, high), w2)

/-- [glaze_joined::relation::linked]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.linked_loop0_loop0.body
  (a : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (w : Slice glaze_proof.field.Fp) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (link : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done link)
  | some p =>
    let a1 ← Array.index_usize a p
    let f ← Array.index_usize a1 j
    let i ← relation.at.E + p
    let f1 ← Slice.index_usize w i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let link1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign link f2
    ok (cont (iter1, link1))

/-- [glaze_joined::relation::linked]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.linked_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (w : Slice glaze_proof.field.Fp) (j : Std.Usize)
  (link : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, link1) => relation.linked_loop0_loop0.body a w j iter1 link1)
    (iter, link)

/-- [glaze_joined::relation::linked]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.linked_loop0.body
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
    let f1 ← Array.index_usize st.link j
    let link ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let link1 ←
      relation.linked_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        st.lambda w j link
    let i1 ← glaze_proof.field.Fp.to_u64 link1
    let i2 ← relation.at.NU + j
    let f2 ← Slice.index_usize w i2
    let a ← Array.index_usize st.upsilon j
    let s ← lift (Array.to_slice a)
    let f3 ← glaze_proof.poly.dot s w 128#usize
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3
    let f5 ← Array.index_usize st.tie j
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f5
    let i3 ← glaze_proof.field.Fp.to_u64 f6
    let i4 ← lift (i1 ||| i3)
    let off1 ← lift (off ||| i4)
    ok (cont (iter1, off1))

/-- [glaze_joined::relation::linked]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.linked_loop0
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (w : Slice glaze_proof.field.Fp) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => relation.linked_loop0.body st w iter1 off1)
    (iter, off)

/-- [glaze_joined::relation::linked]:
    Source: 'glaze/joined/src/relation.rs' -/
@[reducible]
def _root_.glaze_joined.relation.linked
  (st : relation.Statement) (w : Slice glaze_proof.field.Fp) :
  Result Std.U64
  := do
  relation.linked_loop0 { start := 0#usize, «end» := 4#usize } st w 0#u64

/-- [glaze_joined::relation::witness]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop0.body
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
    let i1 ← relation.leaf_place i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i1
    let v2 := index_mut_back f
    let w1 := deref_mut_back v2
    ok (cont (iter1, w1))

/-- [glaze_joined::relation::witness]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (leaf : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.witness_loop0.body leaf iter1 w1)
    (iter, w)

/-- [glaze_joined::relation::witness]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop1.body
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

/-- [glaze_joined::relation::witness]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 257#usize)
  (off : Std.U64) (norm : Std.I64) :
  Result (Std.U64 × Std.I64)
  := do
  loop
    (fun (iter1, off1, norm1) => relation.witness_loop1.body a iter1 off1
      norm1)
    (iter, off, norm)

/-- [glaze_joined::relation::witness]: loop body 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop2.body
  (a : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← 1#i64 <<< 15#i32
    let i3 ← i1 + i2
    let i4 ← i3 >>> 16#i32
    let i5 ← lift (IScalar.hcast .U64 i4)
    let off1 ← lift (off ||| i5)
    ok (cont (iter1, off1))

/-- [glaze_joined::relation::witness]: loop 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => relation.witness_loop2.body a iter1 off1)
    (iter, off)

/-- [glaze_joined::relation::witness]: loop body 3:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop3.body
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

/-- [glaze_joined::relation::witness]: loop 3:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop3
  (iter : core.ops.range.Range Std.Usize)
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (f : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (room : Std.I64)
  (inner : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, room1, inner1) => relation.witness_loop3.body kc f iter1 room1
      inner1)
    (iter, room, inner)

/-- [glaze_joined::relation::witness]: loop body 4:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop4.body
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

/-- [glaze_joined::relation::witness]: loop 4:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop4
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (c : alloc.vec.Vec glaze_proof.field.Fp)
  (phi : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (part : glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.witness_loop4.body c phi part iter1 w1)
    (iter, w)

/-- [glaze_joined::relation::witness]: loop body 6:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop5_loop0.body
  (l : form.Layout) (bits : zeroize.Zeroizing (Array Std.U8 33#usize))
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let i3 ← relation.bits_at l
    let i4 ← relation.first_bit g
    let i5 ← i3 + i4
    let i6 ← i5 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i6
    let v1 := index_mut_back f
    let w1 := deref_mut_back v1
    ok (cont (iter1, w1))

/-- [glaze_joined::relation::witness]: loop 6:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop5_loop0
  (iter : core.ops.range.Range Std.Usize) (l : form.Layout)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bits : zeroize.Zeroizing (Array Std.U8 33#usize)) (g : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.witness_loop5_loop0.body l bits g iter1 w1)
    (iter, w)

/-- [glaze_joined::relation::witness]: loop body 5:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.witness_loop5.body
  (i : Std.I64) (i1 : Std.I64) (i2 : Std.I64) (i3 : Std.I64) (i4 : Std.I64)
  (i5 : Std.I64) (l : form.Layout)
  (values : zeroize.Zeroizing (Array Std.I64 9#usize))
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
          {
            m0 := i,
            m1 := i1,
            b := i2,
            constant := i3,
            slack := i4,
            n1 := i5,
            layout := l
          } g
      let (a1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 33#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) bits
      let i8 ← Array.index_usize relation.GROUPS g
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
          { «end» := i8 }
      let (i9, s1) ← range.split i6 i7 s
      let off1 ← lift (off ||| i9)
      let i10 ← Array.index_usize relation.GROUPS g
      let a2 := index_mut_back s1
      let bits1 := deref_mut_back a2
      let w1 ←
        relation.witness_loop5_loop0 { start := 0#usize, «end» := i10 } l w
          bits1 g
      ok (cont (iter1, w1, off1, bits1))
    else ok (cont (iter1, w, off, bits))

/-- [glaze_joined::relation::witness]: loop 5:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.witness_loop5
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64) (i1 : Std.I64)
  (i2 : Std.I64) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64) (l : form.Layout)
  (w : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) (off : Std.U64)
  (values : zeroize.Zeroizing (Array Std.I64 9#usize))
  (bits : zeroize.Zeroizing (Array Std.U8 33#usize)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64)
  := do
  loop
    (fun (iter1, w1, off1, bits1) => relation.witness_loop5.body i i1 i2 i3 i4
      i5 l values iter1 w1 off1 bits1)
    (iter, w, off, bits)

/-- [glaze_joined::relation::witness]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.witness
  (st : relation.Statement) (block : relation.Block) (pre : relation.Pre)
  (radius : Std.I64) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64)
  := do
  let i ← relation.end st.numbers.layout
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let w ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) v1 { «end» := 128#usize }
  let z ← relation.kappa_hat block.kappa
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) v2 { «end» := 128#usize }
  let s2 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s s1
  let v3 := index_mut_back s2
  let w1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w1
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_proof.field.Fp) v4
      { start := relation.at.NU, «end» := relation.at.PAD }
  let s4 ← lift (Array.to_slice block.nu)
  let s5 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s3 s4
  let leaf ← relation.entries pre
  let v5 := index_mut_back1 s5
  let w2 := deref_mut_back1 v5
  let w3 ←
    relation.witness_loop0 { start := 0#usize, «end» := relation.LEAF } w2 leaf
  let i1 ← Array.index_usize pre.j 0#usize
  let i2 ← Array.index_usize pre.j 1#usize
  let i3 ← lift (i1 ||| i2)
  let i4 ← i3 >>> 5#i32
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← radius >>> 15#i32
  let i7 ← lift (IScalar.hcast .U64 i6)
  let i8 ← lift (i5 ||| i7)
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w3
  let s6 := alloc.vec.Vec.deref v6
  let i9 ← relation.linked st s6
  let off ← lift (i8 ||| i9)
  let (off1, norm) ←
    relation.witness_loop1 { start := 0#usize, «end» := short.DIM } pre.a off
      0#i64
  let off2 ←
    relation.witness_loop2 { start := 0#usize, «end» := 128#usize } block.kappa
      off1
  let (v7, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w3
  let (s7, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v7)
  let ((low, high), s8) ← relation.shell st pre s7
  let z1 ← relation.whole block.kappa
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) z1
  let a1 ← glaze.ring.mul_sparse st.c a
  let kc ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
  let s9 := alloc.vec.Vec.deref st.rotation
  let f ← relation.rotate s9 pre.a
  let room ← st.numbers.b * st.numbers.b
  let v8 := deref_mut_back3 s8
  let w4 := deref_mut_back2 v8
  let (room1, inner) ←
    relation.witness_loop3 { start := 0#usize, «end» := 256#usize } kc f room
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
  let v9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) f
  let i17 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v9
      256#usize
  let i18 ← lift (core.num.I64.wrapping_mul pad i17)
  let inner1 ← lift (core.num.I64.wrapping_add inner i18)
  let i19 ← relation.CUT_BITS - 1#u32
  let i20 ← 1#i64 <<< i19
  let i21 ← lift (core.num.I64.wrapping_add inner1 i20)
  let n1 ← i21 >>> relation.CUT_BITS
  let s10 ← lift (Array.to_slice st.c)
  let v10 ← relation.residues s10
  let c ← relation.at_roots v10
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) f
  let s11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)
      v11 { «end» := 256#usize }
  let v12 ← relation.residues s11
  let v13 ← relation.at_roots v12
  let phi ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v13
  let f1 ← glaze_proof.field.Fp.new 256#u64
  let part ← glaze_proof.field.Fp.inverse f1
  let w5 ←
    relation.witness_loop4 { start := 0#usize, «end» := 128#usize } w4 c phi
      part
  let i22 ← lift (radius &&& 32767#i64)
  let r ← glaze_proof.field.Fp.from_i64 i22
  let f2 ← glaze_proof.field.Fp.from_i64 pad
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) f
  let i23 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v14
      256#usize
  let f3 ← glaze_proof.field.Fp.from_i64 i23
  let f4 ← glaze_proof.field.Fp.from_i64 n1
  let (v15, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w5
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v15 relation.at.PAD
  let v16 := index_mut_back2 f2
  let w6 := deref_mut_back4 v16
  let (v17, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w6
  let (_, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v17 relation.at.RADIUS
  let v18 := index_mut_back3 r
  let w7 := deref_mut_back5 v18
  let (v19, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w7
  let (_, index_mut_back4) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v19 relation.at.LAST
  let v20 := index_mut_back4 f3
  let w8 := deref_mut_back6 v20
  let (v21, deref_mut_back7) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w8
  let (_, index_mut_back5) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v21 relation.at.N1
  let f5 ← glaze_proof.field.Fp.from_i64 st.numbers.constant
  let f6 ← glaze_proof.field.Fp.from_i64 st.numbers.m0
  let v22 := index_mut_back5 f4
  let w9 := deref_mut_back7 v22
  let v23 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w9
  let f7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v23 relation.at.N1
  let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let f9 ← glaze_proof.field.Fp.from_i64 st.numbers.m1
  let f10 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f9 r
  let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 f10
  let f12 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul r f11
  let proved ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f5 f12
  let v24 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w9
  let i24 ← st.attempt % 4#u64
  let i25 ← lift (UScalar.cast .Usize i24)
  let i26 ← relation.at.E + i25
  let f13 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v24 i26
  let f14 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub st.score f13
  let f15 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f14 proved
  let slack ← glaze_proof.field.Fp.centered f15
  let i27 ← relation.NORM * relation.NORM
  let i28 ← lift (core.num.I64.wrapping_sub i27 norm)
  let i29 ← lift (core.num.I64.wrapping_sub radius low)
  let i30 ← lift (core.num.I64.wrapping_sub high radius)
  let i31 ← lift (core.num.I64.wrapping_add pad pad)
  let i32 ← lift (core.num.I64.wrapping_sub i31 x)
  let i33 ← lift (core.num.I64.wrapping_add n1 st.numbers.n1)
  let i34 ← n1 <<< relation.CUT_BITS
  let i35 ← lift (core.num.I64.wrapping_sub inner1 i34)
  let i36 ← relation.CUT_BITS - 1#u32
  let i37 ← 1#i64 <<< i36
  let i38 ← lift (core.num.I64.wrapping_add i35 i37)
  let i39 ← lift (core.num.I64.wrapping_add slack st.numbers.slack)
  let values ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 9#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 9#usize [ i28, 0#i64, i29, i30, x, i32, i33, i38, i39 ])
  let a2 := Array.repeat 33#usize 0#u8
  let bits ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 33#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  let s12 ← lift (Array.to_slice relation.GROUPS)
  let i40 := Slice.len s12
  relation.witness_loop5 { start := 0#usize, «end» := i40 } st.numbers.m0
    st.numbers.m1 st.numbers.b st.numbers.constant st.numbers.slack
    st.numbers.n1 st.numbers.layout w9 off2 values bits

/-- [glaze_joined::relation::{impl core::ops::drop::Drop for glaze_joined::relation::Sent}::drop]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.Sent.Insts.CoreOpsDropDrop.drop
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

/-- [glaze_joined::relation::opening]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.opening_loop0.body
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

/-- [glaze_joined::relation::opening]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.opening_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => relation.opening_loop0.body a iter1 bytes1)
    (iter, bytes)

/-- [glaze_joined::relation::opening]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.opening_loop1.body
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

/-- [glaze_joined::relation::opening]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.opening_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I16)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => relation.opening_loop1.body v iter1 bytes1)
    (iter, bytes)

/-- [glaze_joined::relation::opening]: loop body 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.opening_loop2.body
  (a : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (a1 : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (t : glaze_proof.hash.Transcript) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.hash.Transcript) glaze_proof.hash.Transcript)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 108#u8, 97#u8, 109#u8, 98#u8, 100#u8, 97#u8 ]))
    let a2 ← Array.index_usize a j
    let s1 ← lift (Array.to_slice a2)
    let t1 ← glaze_proof.hash.Transcript.absorb_fps t s s1
    let s2 ←
      lift (Array.to_slice
        (Array.make 7#usize [
          117#u8, 112#u8, 115#u8, 105#u8, 108#u8, 111#u8, 110#u8
          ]))
    let a3 ← Array.index_usize a1 j
    let s3 ← lift (Array.to_slice a3)
    let t2 ← glaze_proof.hash.Transcript.absorb_fps t1 s2 s3
    ok (cont (iter1, t2))

/-- [glaze_joined::relation::opening]: loop 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.opening_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (a1 : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (t : glaze_proof.hash.Transcript) :
  Result glaze_proof.hash.Transcript
  := do
  loop
    (fun (iter1, t1) => relation.opening_loop2.body a a1 iter1 t1)
    (iter, t)

/-- [glaze_joined::relation::opening]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.opening
  (st : relation.Statement) (m : relation.Sent) :
  Result glaze_proof.hash.Transcript
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 112#u8, 114#u8, 111#u8, 111#u8, 102#u8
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
      { «end» := st.numbers.layout.block.digest }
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
  let i ← 2#usize * short.DIM
  let i1 ← i * short.DIM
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
  let i2 ← short.DIM * short.DIM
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
  let t9 ←
    relation.opening_loop2 { start := 0#usize, «end» := 4#usize } st.lambda
      st.upsilon t8
  let s17 ←
    lift (Array.to_slice (Array.make 3#usize [ 116#u8, 105#u8, 101#u8 ]))
  let s18 ← lift (Array.to_slice st.tie)
  let t10 ← glaze_proof.hash.Transcript.absorb_fps t9 s17 s18
  let s19 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 99#u8, 111#u8, 114#u8, 101#u8 ]))
  let s20 ← lift (Array.to_slice (Array.make 1#usize [ st.score ]))
  let t11 ← glaze_proof.hash.Transcript.absorb_fps t10 s19 s20
  let s21 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 105#u8, 110#u8, 107#u8 ]))
  let s22 ← lift (Array.to_slice st.link)
  let t12 ← glaze_proof.hash.Transcript.absorb_fps t11 s21 s22
  let s23 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 101#u8, 97#u8, 102#u8 ]))
  let s24 := alloc.vec.Vec.deref m.leaf
  let t13 ← glaze_proof.hash.Transcript.absorb_fps t12 s23 s24
  let s25 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 97#u8, 108#u8, 116#u8 ]))
  let s26 ← lift (Array.to_slice m.salt)
  glaze_proof.hash.Transcript.absorb t13 s25 s26

/-- [glaze_joined::relation::with_mask]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.with_mask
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

/-- [glaze_joined::relation::absorb_later]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.absorb_later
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

/-- [glaze_joined::relation::add_columns]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.add_columns_loop0_loop0.body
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

/-- [glaze_joined::relation::add_columns]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.add_columns_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) (a : Std.I32) (b : Std.I32)
  (row : Slice Std.I16) :
  Result ((Array Std.I64 257#usize) × (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, low1, high1) => relation.add_columns_loop0_loop0.body a b row
      iter1 low1 high1)
    (iter, low, high)

/-- [glaze_joined::relation::add_columns]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.add_columns_loop0.body
  (matrix : Slice Std.I16) (w : Slice glaze_proof.field.Fp)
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
    let i2 ← t * short.DIM
    let i3 ← t + 1#usize
    let i4 ← i3 * short.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) matrix { start := i2, «end» := i4 }
    let (low1, high1) ←
      relation.add_columns_loop0_loop0 { start := 0#usize, «end» := short.DIM }
        low high a b row
    ok (cont (iter1, low1, high1))

/-- [glaze_joined::relation::add_columns]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.add_columns_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : Slice Std.I16)
  (w : Slice glaze_proof.field.Fp) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) :
  Result ((Array Std.I64 257#usize) × (Array Std.I64 257#usize))
  := do
  loop
    (fun (iter1, low1, high1) => relation.add_columns_loop0.body matrix w iter1
      low1 high1)
    (iter, low, high)

/-- [glaze_joined::relation::add_columns]: loop body 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.add_columns_loop1.body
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

/-- [glaze_joined::relation::add_columns]: loop 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.add_columns_loop1
  (iter : core.ops.range.Range Std.Usize) (sign1 : glaze_proof.field.Fp)
  (out : Slice glaze_proof.field.Fp) (low : Array Std.I64 257#usize)
  (high : Array Std.I64 257#usize) (up : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1) => relation.add_columns_loop1.body sign1 low high up
      iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::add_columns]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.add_columns
  (matrix : Slice Std.I16) (w : Slice glaze_proof.field.Fp)
  (sign1 : glaze_proof.field.Fp) (out : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let low := Array.repeat 257#usize 0#i64
  let high := Array.repeat 257#usize 0#i64
  let i := Slice.len w
  let (low1, high1) ←
    relation.add_columns_loop0 { start := 0#usize, «end» := i } matrix w low
      high
  let i1 ← 1#u64 <<< 22#i32
  let up ← glaze_proof.field.Fp.new i1
  relation.add_columns_loop1 { start := 0#usize, «end» := short.DIM } sign1 out
    low1 high1 up

/-- [glaze_joined::relation::add_range]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.add_range_loop.body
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
    let i4 ← range.weight i3 i
    let f1 ← glaze_proof.field.Fp.new i4
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul g f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let s := index_mut_back f3
    ok (cont (iter1, s))

/-- [glaze_joined::relation::add_range]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.add_range_loop
  (iter : core.ops.range.Range Std.Usize)
  (on_bits : Slice glaze_proof.field.Fp) (numbers : relation.Numbers)
  (group : Std.Usize) (g : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, on_bits1) => relation.add_range_loop.body numbers group g
      iter1 on_bits1)
    (iter, on_bits)

/-- [glaze_joined::relation::add_range]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.add_range
  (on_bits : Slice glaze_proof.field.Fp) (numbers : relation.Numbers)
  (group : Std.Usize) (g : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let i ← Array.index_usize relation.GROUPS group
  relation.add_range_loop { start := 0#usize, «end» := i } on_bits numbers
    group g

/-- [glaze_joined::relation::back]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.back
  (s : Std.Usize) (shift : Std.U8) : Result glaze_proof.field.Fp := do
  let i ← s + 32#usize
  let i1 ← lift (UScalar.cast .Usize shift)
  let i2 ← i - i1
  let i3 ← i2 % 32#usize
  let i4 ← lift (UScalar.cast .U64 i3)
  glaze_proof.field.Fp.new i4

/-- [glaze_joined::relation::sum_shell]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_shell_loop0.body
  (g : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← relation.at.A + i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i1
    let f1 ← Slice.index_usize g 0#usize
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let v := index_mut_back f2
    ok (cont (iter1, { out with quad := v }))

/-- [glaze_joined::relation::sum_shell]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_shell_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice glaze_proof.field.Fp)
  (out : argument.Sum) :
  Result argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_shell_loop0.body g iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::sum_shell]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_shell_loop1.body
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

/-- [glaze_joined::relation::sum_shell]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_shell_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 2#usize)
  (g : Slice glaze_proof.field.Fp) (on_bits : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, on_bits1) => relation.sum_shell_loop1.body a g iter1 on_bits1)
    (iter, on_bits)

/-- [glaze_joined::relation::sum_shell]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.sum_shell
  (st : relation.Statement) (g : Slice glaze_proof.field.Fp)
  (out : argument.Sum) (on_bits : Slice glaze_proof.field.Fp) :
  Result (argument.Sum × (Slice glaze_proof.field.Fp))
  := do
  let out1 ←
    relation.sum_shell_loop0 { start := 0#usize, «end» := short.DIM } g out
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
  let i3 ← relation.product relation.at.SECOND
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

/-- [glaze_joined::relation::sum_roots]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_roots_loop.body
  (c : Slice glaze_proof.field.Fp) (gamma : Slice glaze_proof.field.Fp)
  (length : glaze_proof.field.Fp) (part : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum)
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum ×
    (alloc.vec.Vec glaze_proof.field.Fp)) (argument.Sum × (alloc.vec.Vec
    glaze_proof.field.Fp)))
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

/-- [glaze_joined::relation::sum_roots]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_roots_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice glaze_proof.field.Fp)
  (gamma : Slice glaze_proof.field.Fp) (out : argument.Sum)
  (length : glaze_proof.field.Fp) (part : glaze_proof.field.Fp)
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, out1, h1) => relation.sum_roots_loop.body c gamma length part
      iter1 out1 h1)
    (iter, out, h)

/-- [glaze_joined::relation::sum_roots]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.sum_roots
  (st : relation.Statement) (c : Slice glaze_proof.field.Fp)
  (gamma : Slice glaze_proof.field.Fp) (out : argument.Sum)
  (on_bits : Slice glaze_proof.field.Fp) :
  Result (argument.Sum × (Slice glaze_proof.field.Fp))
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
      { start := relation.at.A, «end» := relation.at.MU }
  let s3 ← relation.add_columns s s1 f15 s2
  let v2 := index_mut_back3 s3
  let v3 := index_mut_back f2
  ok ({ lin := v2, quad := v3, target := f5 }, on_bits2)

/-- [glaze_joined::relation::sum_score]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_score_loop.body
  (g : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← relation.at.KAPPA + j
    let i1 ← relation.product i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i1
    let f1 ← Slice.index_usize g 0#usize
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let v := index_mut_back f2
    ok (cont (iter1, { out with quad := v }))

/-- [glaze_joined::relation::sum_score]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_score_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice glaze_proof.field.Fp)
  (out : argument.Sum) :
  Result argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_score_loop.body g iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::sum_score]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.sum_score
  (st : relation.Statement) (g : Slice glaze_proof.field.Fp)
  (out : argument.Sum) (on_bits : Slice glaze_proof.field.Fp) :
  Result (argument.Sum × (Slice glaze_proof.field.Fp))
  := do
  let out1 ←
    relation.sum_score_loop { start := 0#usize, «end» := 128#usize } g out
  let i ← relation.product relation.at.PAD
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
  let i4 ← st.attempt % 4#u64
  let i5 ← lift (UScalar.cast .Usize i4)
  let i6 ← relation.at.E + i5
  let (f22, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v i6
  let f23 ← Slice.index_usize g 2#usize
  let f24 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f22 f23
  let v1 := index_mut_back f2
  let i7 ← relation.product relation.at.RADIUS
  let (f25, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v1 i7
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
  let i8 ← st.numbers.constant - st.numbers.slack
  let f38 ← glaze_proof.field.Fp.from_i64 i8
  let f39 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f38 st.score
  let f40 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f37 f39
  let f41 ←
    glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f21 f40
  let v3 := index_mut_back2 f24
  let v4 := index_mut_back4 f34
  ok ({ lin := v3, quad := v4, target := f41 }, on_bits3)

/-- [glaze_joined::relation::sum]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_loop0_loop0.body
  (a : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) (j : Std.Usize)
  (link : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ← relation.at.E + p
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let a1 ← Array.index_usize a p
    let f1 ← Array.index_usize a1 j
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul link f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let v1 := index_mut_back f3
    ok (cont (iter1, v1))

/-- [glaze_joined::relation::sum]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (j : Std.Usize)
  (link : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => relation.sum_loop0_loop0.body a j link iter1 v1)
    (iter, v)

/-- [glaze_joined::relation::sum]: loop body 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_loop0_loop1.body
  (a : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) (j : Std.Usize)
  (tie : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← relation.at.KAPPA + i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i1
    let a1 ← Array.index_usize a j
    let f1 ← Array.index_usize a1 i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul tie f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let v1 := index_mut_back f3
    ok (cont (iter1, v1))

/-- [glaze_joined::relation::sum]: loop 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (j : Std.Usize)
  (tie : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => relation.sum_loop0_loop1.body a j tie iter1 v1)
    (iter, v)

/-- [glaze_joined::relation::sum]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_loop0.body
  (st : relation.Statement) (gamma : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    (relation.Statement × argument.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (st, out))
  | some j =>
    let i ← relation.LINKS
    let i1 ← i + j
    let link ← Slice.index_usize gamma i1
    let i2 ← relation.TIES
    let i3 ← i2 + j
    let tie ← Slice.index_usize gamma i3
    let i4 ← relation.at.MU + j
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i4
    let f1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f link
    let v := index_mut_back f1
    let i5 ← relation.at.NU + j
    let (f2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i5
    let f3 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f2 tie
    let f4 ← Array.index_usize st.link j
    let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul link f4
    let f6 ← Array.index_usize st.tie j
    let f7 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul tie f6
    let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f5 f7
    let f9 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out.target
        f8
    let v1 := index_mut_back1 f3
    let v2 ←
      relation.sum_loop0_loop0 { start := 0#usize, «end» := 4#usize } 
        st.lambda v1 j link
    let v3 ←
      relation.sum_loop0_loop1 { start := 0#usize, «end» := 128#usize }
        st.upsilon v2 j tie
    ok (cont (iter1, { out with lin := v3, target := f9 }))

/-- [glaze_joined::relation::sum]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_loop0
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (gamma : Slice glaze_proof.field.Fp) (out : argument.Sum) :
  Result (relation.Statement × argument.Sum)
  := do
  loop
    (fun (iter1, out1) => relation.sum_loop0.body st gamma iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::sum]: loop body 3:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_loop1.body
  (v : alloc.vec.Vec Std.I64) (gamma : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    argument.Sum)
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

/-- [glaze_joined::relation::sum]: loop 3:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (gamma : Slice glaze_proof.field.Fp) (out : argument.Sum) :
  Result argument.Sum
  := do
  loop
    (fun (iter1, out1) => relation.sum_loop1.body v gamma iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::sum]: loop body 4:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sum_loop2.body
  (st : relation.Statement) (v : alloc.vec.Vec Std.U8)
  (gamma : Slice glaze_proof.field.Fp)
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
    let i1 ← relation.bits_at st.numbers.layout
    let place1 ← i1 + i
    let i2 ← relation.square st.numbers.layout place1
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
    let (f6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 place1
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

/-- [glaze_joined::relation::sum]: loop 4:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sum_loop2
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (v : alloc.vec.Vec Std.U8) (gamma : Slice glaze_proof.field.Fp)
  (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec glaze_proof.field.Fp) (f : glaze_proof.field.Fp)
  (on_bits : Array glaze_proof.field.Fp 215#usize) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v3, v4, f1) => relation.sum_loop2.body st v gamma on_bits
      iter1 v3 v4 f1)
    (iter, v1, v2, f)

/-- [glaze_joined::relation::sum]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.sum
  (su : argument.Setup) (st : relation.Statement)
  (c : Slice glaze_proof.field.Fp) (g : Slice Std.I16) (m : relation.Sent)
  (gamma : Slice glaze_proof.field.Fp) :
  Result argument.Sum
  := do
  let out ← argument.Sum.new su
  let on_bits := Array.repeat 215#usize glaze_proof.field.Fp.ZERO
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp)
      gamma { start := relation.NORMED }
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut on_bits)
  let (out1, s2) ← relation.sum_shell st s out s1
  let on_bits1 := to_slice_mut_back s2
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut on_bits1)
  let (out2, s4) ← relation.sum_roots st c gamma out1 s3
  let i ← relation.LAST_ROW
  let i1 ← i + 1#usize
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp)
      gamma { start := i1 }
  let on_bits2 := to_slice_mut_back1 s4
  let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut on_bits2)
  let (out3, s7) ← relation.sum_score st s5 out2 s6
  let on_bits3 := to_slice_mut_back2 s7
  let (st1, out4) ←
    relation.sum_loop0 { start := 0#usize, «end» := 4#usize } st gamma out3
  let i2 := alloc.vec.Vec.len m.z
  let out5 ←
    relation.sum_loop1 { start := 0#usize, «end» := i2 } m.z gamma out4
  let i3 ← relation.TESTS
  let s8 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp)
      gamma { start := i3 }
  let (s9, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_proof.field.Fp) out5.lin
      { start := relation.at.A, «end» := relation.at.MU }
  let s10 ← relation.add_columns g s8 glaze_proof.field.Fp.ONE s9
  let v := index_mut_back s10
  let (v1, v2, f) ←
    relation.sum_loop2 { start := 0#usize, «end» := relation.BITS } st1 
      m.flips gamma v out5.quad out5.target on_bits3
  ok { lin := v1, quad := v2, target := f }

/-- [glaze_joined::relation::sums]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.sums_loop.body
  (su : argument.Setup) (a : Array Std.U8 70#usize)
  (a1 : Array Std.U8 64#usize) (i : Std.U64) (i1 : Std.I64) (i2 : Std.I64)
  (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (l : form.Layout)
  (a2 : Array Std.I64 256#usize) (v : alloc.vec.Vec Std.I16)
  (a3 : Array Std.U8 2#usize)
  (a4 : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (a5 : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (a6 : Array glaze_proof.field.Fp 4#usize) (f : glaze_proof.field.Fp)
  (a7 : Array glaze_proof.field.Fp 4#usize) (g : Slice Std.I16)
  (m : relation.Sent)
  (gamma : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (c : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    argument.Sum)) (alloc.vec.Vec argument.Sum))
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
          numbers :=
            {
              m0 := i1,
              m1 := i2,
              b := i3,
              constant := i4,
              slack := i5,
              n1 := i6,
              layout := l
            },
          c := a2,
          rotation := v,
          shifts := a3,
          lambda := a4,
          upsilon := a5,
          tie := a6,
          score := f,
          link := a7
        } s g m s1
    let out1 ← alloc.vec.Vec.push out s2
    ok (cont (iter1, out1))

/-- [glaze_joined::relation::sums]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.sums_loop
  (iter : core.ops.range.Range Std.Usize) (su : argument.Setup)
  (a : Array Std.U8 70#usize) (a1 : Array Std.U8 64#usize) (i : Std.U64)
  (i1 : Std.I64) (i2 : Std.I64) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (l : form.Layout) (a2 : Array Std.I64 256#usize)
  (v : alloc.vec.Vec Std.I16) (a3 : Array Std.U8 2#usize)
  (a4 : Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  (a5 : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (a6 : Array glaze_proof.field.Fp 4#usize) (f : glaze_proof.field.Fp)
  (a7 : Array glaze_proof.field.Fp 4#usize) (g : Slice Std.I16)
  (m : relation.Sent)
  (gamma : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (c : alloc.vec.Vec glaze_proof.field.Fp) (out : alloc.vec.Vec argument.Sum) :
  Result (alloc.vec.Vec argument.Sum)
  := do
  loop
    (fun (iter1, out1) => relation.sums_loop.body su a a1 i i1 i2 i3 i4 i5 i6 l
      a2 v a3 a4 a5 a6 f a7 g m gamma c iter1 out1)
    (iter, out)

/-- [glaze_joined::relation::sums]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.sums
  (su : argument.Setup) (st : relation.Statement) (g : Slice Std.I16)
  (m : relation.Sent) (t : glaze_proof.hash.Transcript) :
  Result (alloc.vec.Vec argument.Sum)
  := do
  let i ← relation.constraints st.numbers.layout
  let gamma ← argument.combinations su t i
  let s ← lift (Array.to_slice st.c)
  let v ← relation.residues s
  let c ← relation.at_roots v
  let i1 := alloc.vec.Vec.len gamma
  let out := alloc.vec.Vec.with_capacity argument.Sum i1
  let i2 := alloc.vec.Vec.len gamma
  relation.sums_loop { start := 0#usize, «end» := i2 } su st.context 
    st.binding st.attempt st.numbers.m0 st.numbers.m1 st.numbers.b
    st.numbers.constant st.numbers.slack st.numbers.n1 st.numbers.layout 
    st.c st.rotation st.shifts st.lambda st.upsilon st.tie st.score st.link g m
    gamma c out

/-- [glaze_joined::relation::offsets]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.offsets_loop0.body
  (m : relation.Sent) (iter : core.ops.range.Range Std.Usize)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (relation.Sent × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, d))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) m.leaf i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) d
    let i1 ← relation.leaf_place i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i1
    let v1 := index_mut_back f
    let d1 := deref_mut_back v1
    ok (cont (iter1, d1))

/-- [glaze_joined::relation::offsets]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.offsets_loop0
  (iter : core.ops.range.Range Std.Usize) (m : relation.Sent)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (relation.Sent × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, d1) => relation.offsets_loop0.body m iter1 d1)
    (iter, d)

/-- [glaze_joined::relation::offsets]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.offsets_loop1.body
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
    let i ← relation.at.Y + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i
    let v2 := index_mut_back f
    let d1 := deref_mut_back v2
    ok (cont (iter1, d1))

/-- [glaze_joined::relation::offsets]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.offsets_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, d1) => relation.offsets_loop1.body v iter1 d1)
    (iter, d)

/-- [glaze_joined::relation::offsets]: loop body 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.offsets_loop2.body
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
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) d
    let i1 ← relation.later_place i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i1
    let v2 := index_mut_back f
    let d1 := deref_mut_back v2
    ok (cont (iter1, d1))

/-- [glaze_joined::relation::offsets]: loop 2:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.offsets_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (d : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, d1) => relation.offsets_loop2.body v iter1 d1)
    (iter, d)

/-- [glaze_joined::relation::offsets]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.offsets
  (l : form.Layout) (m : relation.Sent) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let i ← relation.end l
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let d ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (m1, d1) ←
    relation.offsets_loop0 { start := 0#usize, «end» := relation.LEAF } m d
  let i1 := alloc.vec.Vec.len m1.masked
  let d2 ←
    relation.offsets_loop1 { start := 0#usize, «end» := i1 } m1.masked d1
  relation.offsets_loop2 { start := 0#usize, «end» := relation.LATER } 
    m1.later d2

/-- [glaze_joined::relation::write_entries]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.write_entries_loop0.body
  (l : form.Layout) (v : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize) (w : argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer)
    argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v j
    let i1 ← l.test.z_bits - 1#u32
    let i2 ← 1#i64 <<< i1
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let moved ← lift (IScalar.hcast .U64 i3)
    let i4 ← 1#u64 <<< l.test.z_bits
    let i5 ← i4 - 1#u64
    let i6 ← lift (moved &&& i5)
    let w1 ← argument.Writer.bits w i6 l.test.z_bits
    ok (cont (iter1, w1))

/-- [glaze_joined::relation::write_entries]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.write_entries_loop0
  (iter : core.ops.range.Range Std.Usize) (l : form.Layout)
  (v : alloc.vec.Vec Std.I64) (w : argument.Writer) :
  Result argument.Writer
  := do
  loop
    (fun (iter1, w1) => relation.write_entries_loop0.body l v iter1 w1)
    (iter, w)

/-- [glaze_joined::relation::write_entries]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.write_entries_loop1.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (w : argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer)
    argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let w1 ← argument.Writer.bits w i2 1#u32
    ok (cont (iter1, w1))

/-- [glaze_joined::relation::write_entries]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.write_entries_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (w : argument.Writer) :
  Result argument.Writer
  := do
  loop
    (fun (iter1, w1) => relation.write_entries_loop1.body v iter1 w1)
    (iter, w)

/-- [glaze_joined::relation::write_entries]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.write_entries
  (l : form.Layout) (m : relation.Sent) (w : argument.Writer) :
  Result argument.Writer
  := do
  let s := alloc.vec.Vec.deref m.leaf
  let w1 ← argument.Writer.fps w s
  let s1 ← lift (Array.to_slice m.salt)
  let w2 ← argument.Writer.bytes w1 s1
  let s2 := alloc.vec.Vec.deref m.masked
  let w3 ← argument.Writer.fps w2 s2
  let i := alloc.vec.Vec.len m.z
  let w4 ←
    relation.write_entries_loop0 { start := 0#usize, «end» := i } l m.z w3
  let s3 := alloc.vec.Vec.deref m.later
  let w5 ← argument.Writer.fps w4 s3
  relation.write_entries_loop1 { start := 0#usize, «end» := relation.BITS }
    m.flips w5

/-- [glaze_joined::relation::write]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.write
  (l : form.Layout) (m : relation.Sent) : Result argument.Writer := do
  let i ← form.Layout.most_proof l
  let w ← argument.Writer.new i
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) m.root
      { «end» := l.block.digest }
  let w1 ← argument.Writer.bytes w s
  let s1 := alloc.vec.Vec.deref m.test
  let w2 ← argument.Writer.fps w1 s1
  relation.write_entries l m w2

/-- [glaze_joined::relation::read_entries]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.read_entries_loop0.body
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (r : glaze_proof.pack.Reader) (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.pack.Reader × (alloc.vec.Vec Std.I64)) ((Slice Std.U8) ×
    Std.Usize × Bool × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, r.ok, z))
  | some j =>
    let (i1, r1) ← glaze_proof.pack.Reader.bits r i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← i - 1#u32
    let i4 ← 1#i64 <<< i3
    let moved ← i2 - i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) z
        j
    let z1 := index_mut_back moved
    ok (cont (iter1, r1, z1))

/-- [glaze_joined::relation::read_entries]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.read_entries_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (r : glaze_proof.pack.Reader) (z : alloc.vec.Vec Std.I64) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, r1, z1) => relation.read_entries_loop0.body i iter1 r1 z1)
    (iter, r, z)

/-- [glaze_joined::relation::read_entries]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.read_entries_loop1.body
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

/-- [glaze_joined::relation::read_entries]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.read_entries_loop1
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (flips : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U8) × Std.Usize × Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, r1, flips1) => relation.read_entries_loop1.body iter1 r1
      flips1)
    (iter, r, flips)

/-- [glaze_joined::relation::read_entries]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.read_entries
  (l : form.Layout) (context : Slice Std.U8) (root : Array Std.U8 64#usize)
  (test : alloc.vec.Vec glaze_proof.field.Fp) (r : glaze_proof.pack.Reader) :
  Result (relation.Sent × glaze_proof.pack.Reader)
  := do
  let s := alloc.vec.Vec.deref test
  let block ← argument.digest l.block context root s
  let (leaf, r1) ← glaze_proof.pack.Reader.fps r relation.LEAF
  let salt := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
  let (v, r2) ← glaze_proof.pack.Reader.bytes r1 32#usize
  let s2 := alloc.vec.Vec.deref v
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  let (masked, r3) ← glaze_proof.pack.Reader.fps r2 l.test.rows
  let z ← alloc.vec.from_elem core.clone.CloneI64 0#i64 l.test.rows
  let i := alloc.vec.Vec.len z
  let salt1 := to_slice_mut_back s3
  let (s4, i1, b, z1) ←
    relation.read_entries_loop0 { start := 0#usize, «end» := i } l.test.z_bits
      r3 z
  let (later, r4) ←
    glaze_proof.pack.Reader.fps { b := s4, «at» := i1, ok := b } relation.LATER
  let flips := alloc.vec.Vec.with_capacity Std.U8 relation.BITS
  let (s5, i2, b1, flips1) ←
    relation.read_entries_loop1 { start := 0#usize, «end» := relation.BITS } r4
      flips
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
     }, { b := s5, «at» := i2, ok := b1 })

/-- [glaze_joined::relation::read]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.read
  (l : form.Layout) (context : Slice Std.U8) (r : glaze_proof.pack.Reader) :
  Result (relation.Sent × glaze_proof.pack.Reader)
  := do
  let (root, r1) ← glaze_proof.pack.Reader.digest r l.block.digest
  let i ← form.Params.test_length l.block
  let i1 ← l.block.tests * i
  let (test, r2) ← glaze_proof.pack.Reader.fps r1 i1
  relation.read_entries l context root test r2

/-- [glaze_joined::relation::open_leaf]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.open_leaf_loop.body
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
    let i1 ← relation.leaf_place i
    let f ← Slice.index_usize w i1
    let i2 ← relation.leaf_place i
    let f1 ← Slice.index_usize mask i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let leaf1 ← alloc.vec.Vec.push leaf f2
    ok (cont (iter1, leaf1))

/-- [glaze_joined::relation::open_leaf]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.open_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (leaf : alloc.vec.Vec glaze_proof.field.Fp)
  :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, leaf1) => relation.open_leaf_loop.body mask w iter1 leaf1)
    (iter, leaf)

/-- [glaze_joined::relation::open_leaf]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.open_leaf
  (b : relation.Block) (c : argument.Committed)
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (salt : Array Std.U8 32#usize) :
  Result relation.Sent
  := do
  let leaf := alloc.vec.Vec.with_capacity glaze_proof.field.Fp relation.LEAF
  let leaf1 ←
    relation.open_leaf_loop { start := 0#usize, «end» := relation.LEAF } mask w
      leaf
  let a ← argument.Committed.root c
  let root ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
  let s ← argument.Committed.test c
  let test ←
    alloc.slice.Slice.to_vec glaze_proof.field.Fp.Insts.CoreCloneClone s
  let s1 := alloc.vec.Vec.deref test
  ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s1
  let s2 ← lift (Array.to_slice b.context)
  let s3 := alloc.vec.Vec.deref test
  let block ← argument.digest b.layout.block s2 root s3
  let later := alloc.vec.Vec.with_capacity glaze_proof.field.Fp relation.LATER
  let flips := alloc.vec.Vec.with_capacity Std.U8 relation.BITS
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

/-- [glaze_joined::relation::trials]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.trials_loop0_loop0.body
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

/-- [glaze_joined::relation::trials]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.trials_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (masked : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, masked1) => relation.trials_loop0_loop0.body mask y iter1
      masked1)
    (iter, masked)

/-- [glaze_joined::relation::trials]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.trials_loop0.body
  (l : form.Layout) (rows1 : Std.Usize) (i : Std.I64) (i1 : Std.I64)
  (i2 : Std.U32) (i3 : Std.I128) (i4 : Std.I128)
  (t : glaze_proof.hash.Transcript) (mask : Slice glaze_proof.field.Fp)
  (a : Array Std.I32 257#usize) (rounder : glaze.normal.Rounder)
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw)
    ((Option relation.Trial) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (none, d))
  | some _ =>
    let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 l.test.rows
    let y ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 l.test.rows
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (d1, s1) ←
      short.mask
        {
          rows := rows1,
          sigma := i,
          bound := i1,
          z_bits := i2,
          per_square := i3,
          log_m := i4
        } d rounder s
    let v3 := alloc.vec.Vec.with_capacity glaze_proof.field.Fp l.test.rows
    let masked ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v3
    let v4 := deref_mut_back1 s1
    let y1 := deref_mut_back v4
    let masked1 ←
      relation.trials_loop0_loop0 { start := 0#usize, «end» := l.test.rows }
        mask y1 masked
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s2 := alloc.vec.Vec.deref v5
    let (_, s3) ← relation.with_mask t s2
    let (v6, _) ←
      short.matrix
        {
          rows := rows1,
          sigma := i,
          bound := i1,
          z_bits := i2,
          per_square := i3,
          log_m := i4
        } s3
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
    let s7 ← short.respond s4 a s5 s6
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
    let (b, d2) ←
      short.keep
        {
          rows := rows1,
          sigma := i,
          bound := i1,
          z_bits := i2,
          per_square := i3,
          log_m := i4
        } d1 s8 s9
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

/-- [glaze_joined::relation::trials]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.trials_loop0
  (l : form.Layout) (iter : core.ops.range.Range Std.Usize) (rows1 : Std.Usize)
  (i : Std.I64) (i1 : Std.I64) (i2 : Std.U32) (i3 : Std.I128) (i4 : Std.I128)
  (t : glaze_proof.hash.Transcript) (mask : Slice glaze_proof.field.Fp)
  (a : Array Std.I32 257#usize) (d : glaze.draw.Draw)
  (rounder : glaze.normal.Rounder) :
  Result ((Option relation.Trial) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, d1) => relation.trials_loop0.body l rows1 i i1 i2 i3 i4 t mask
      a rounder iter1 d1)
    (iter, d)

/-- [glaze_joined::relation::trials]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.trials
  (l : form.Layout) (t : glaze_proof.hash.Transcript)
  (mask : Slice glaze_proof.field.Fp) (a : Array Std.I32 257#usize)
  (d : glaze.draw.Draw) :
  Result ((Option relation.Trial) × glaze.draw.Draw)
  := do
  let rounder ← glaze.normal.Rounder.new
  let i ← short.TRIALS
  relation.trials_loop0 l { start := 0#usize, «end» := i } l.test.rows
    l.test.sigma l.test.bound l.test.z_bits l.test.per_square l.test.log_m t
    mask a d rounder

/-- [glaze_joined::relation::after_test]: loop body 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.after_test_loop0.body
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
    let i1 ← relation.later_place i
    let f ← Slice.index_usize w i1
    let i2 ← relation.later_place i
    let f1 ← Slice.index_usize mask i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let v ← alloc.vec.Vec.push m.later f2
    ok (cont (iter1, { m with later := v }))

/-- [glaze_joined::relation::after_test]: loop 0:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.after_test_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (m : relation.Sent) :
  Result relation.Sent
  := do
  loop
    (fun (iter1, m1) => relation.after_test_loop0.body mask w iter1 m1)
    (iter, m)

/-- [glaze_joined::relation::after_test]: loop body 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.relation.after_test_loop1.body
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (m : relation.Sent) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relation.Sent)
    relation.Sent)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let i1 ← bits + i
    let f ← Slice.index_usize w i1
    let i2 ← glaze_proof.field.Fp.to_u64 f
    let i3 ← bits + i
    let f1 ← Slice.index_usize mask i3
    let i4 ← glaze_proof.field.Fp.to_u64 f1
    let i5 ← lift (i2 ^^^ i4)
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U8 i6)
    let v ← alloc.vec.Vec.push m.flips i7
    ok (cont (iter1, { m with flips := v }))

/-- [glaze_joined::relation::after_test]: loop 1:
    Source: 'glaze/joined/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_joined.relation.after_test_loop1
  (iter : core.ops.range.Range Std.Usize) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (m : relation.Sent) (bits : Std.Usize) :
  Result relation.Sent
  := do
  loop
    (fun (iter1, m1) => relation.after_test_loop1.body mask w bits iter1 m1)
    (iter, m)

/-- [glaze_joined::relation::after_test]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.after_test
  (l : form.Layout) (mask : Slice glaze_proof.field.Fp)
  (w : Slice glaze_proof.field.Fp) (m : relation.Sent)
  (t : glaze_proof.hash.Transcript) :
  Result (glaze_proof.hash.Transcript × relation.Sent)
  := do
  let bits ← relation.bits_at l
  let m1 ←
    relation.after_test_loop0 { start := 0#usize, «end» := relation.LATER }
      mask w m
  let m2 ←
    relation.after_test_loop1 { start := 0#usize, «end» := relation.BITS } mask
      w m1 bits
  let s := alloc.vec.Vec.deref m2.masked
  let (t1, _) ← relation.with_mask t s
  let t2 ← relation.absorb_later t1 m2
  ok (t2, m2)

/-- [glaze_joined::relation::conclude]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.conclude
  (su : argument.Setup) (st : relation.Statement) (c : argument.Committed)
  (mask : Slice glaze_proof.field.Fp) (w : Slice glaze_proof.field.Fp)
  (m : relation.Sent) (t : glaze_proof.hash.Transcript) (kept : relation.Trial)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) relation.Fail)
  := do
  let (t1, m1) ←
    relation.after_test st.numbers.layout mask w
      { m with masked := kept.masked, z := kept.z } t
  let out ← relation.write st.numbers.layout m1
  let s ← lift (Array.to_slice st.context)
  let z ← relation.offsets st.numbers.layout m1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref kept.g
  let v1 ← relation.sums su st s2 m1 t1
  let s3 := alloc.vec.Vec.deref v1
  let (b, out1) ← argument.finish su s c s1 s3 t1 out
  if b
  then let v2 ← argument.Writer.finish out1
       ok (core.result.Result.Ok v2)
  else ok (core.result.Result.Err relation.Fail.Tries)

/-- [glaze_joined::relation::draws]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.draws
  (st : relation.Statement) (block : relation.Block) (fresh : Slice Std.U8) :
  Result glaze.draw.Draw
  := do
  let s ← lift (Array.to_slice block.context)
  let a ← lift (core.num.U64.to_le_bytes st.attempt)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice block.seed)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, fresh ]))
  glaze.draw.Draw.new (Rust.toStr "glaze-joined/trials") s3

/-- [glaze_joined::relation::prove]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.prove
  (st : relation.Statement) (block : relation.Block) (cap : Slice Std.U8)
  (pre : relation.Pre) (radius : Std.I64) (fresh : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) relation.Fail)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 st.context
      block.context
  let (n, same) ←
    if b
    then
      do
      let b1 ←
        form.Layout.Insts.CoreCmpPartialEqLayout.eq st.numbers.layout
          block.layout
      ok (st.numbers, b1)
    else ok (st.numbers, false)
  let b1 ← relation.well_formed { st with numbers := n }
  if b1
  then
    if same
    then
      let i := Slice.len cap
      let i1 ← form.Params.cap_bytes block.layout.block
      if i != i1
      then ok (core.result.Result.Err relation.Fail.Form)
      else
        let (w, off) ←
          relation.witness { st with numbers := n } block pre radius
        let b2 ← ct.open core.core.marker.CopyBool (off != 0#u64)
        if b2
        then ok (core.result.Result.Err relation.Fail.Witness)
        else
          let su ← relation.setup block.layout
          let s ← lift (Array.to_slice block.context)
          let coins ← argument.coins s block.seed
          let (mask, coins1) ← relation.committed block coins
          let s1 ← lift (Array.to_slice block.context)
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
          let s2 := alloc.vec.Vec.deref v
          let (o, _) ← argument.reopen su s1 s2 coins1 cap
          let r ← core.option.Option.ok_or o relation.Fail.Form
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
            let s3 := alloc.vec.Vec.deref v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
            let s4 := alloc.vec.Vec.deref v2
            let z ← relation.salt block st.attempt
            let a ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let m ← relation.open_leaf block val s3 s4 a
            let t ← relation.opening { st with numbers := n } m
            let v3 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
            let s5 := alloc.vec.Vec.deref v3
            let d ← relation.draws { st with numbers := n } block fresh
            let (o1, _) ← relation.trials block.layout t s5 pre.a d
            let r1 ← core.option.Option.ok_or o1 relation.Fail.Tries
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let v4 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) mask
              let s6 := alloc.vec.Vec.deref v4
              let v5 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) w
              let s7 := alloc.vec.Vec.deref v5
              relation.conclude su { st with numbers := n } val s6 s7 m t val1
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame relation.Fail)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame relation.Fail)
              residual
    else ok (core.result.Result.Err relation.Fail.Form)
  else ok (core.result.Result.Err relation.Fail.Form)

/-- [glaze_joined::relation::accept]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.accept
  (st : relation.Statement) (m : relation.Sent)
  (t : glaze_proof.hash.Transcript) (g : Slice Std.I16)
  (r : glaze_proof.pack.Reader) :
  Result ((Option relation.Opened) × glaze_proof.pack.Reader)
  := do
  let su ← relation.setup st.numbers.layout
  let t1 ← relation.absorb_later t m
  let sums ← relation.sums su st g m t1
  let s ← lift (Array.to_slice st.context)
  let s1 := alloc.vec.Vec.deref m.test
  let z ← relation.offsets st.numbers.layout m
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v
  let s3 := alloc.vec.Vec.deref sums
  let (o, r1) ← argument.check su s m.root s1 s2 s3 t1 r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (b, r2) ← glaze_proof.pack.Reader.end r1
    if b
    then
      let s4 ← lift (Array.to_slice st.context)
      let s5 := alloc.vec.Vec.deref m.leaf
      let a ← relation.leaf_digest st.numbers.layout s4 st.attempt m.salt s5
      ok (some { block := m.block, leaf := a }, r2)
    else ok (none, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        relation.Opened residual
    ok (o1, r1)

/-- [glaze_joined::relation::verify]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.verify
  (st : relation.Statement) (proof : Slice Std.U8) :
  Result (Option relation.Opened)
  := do
  let b ← relation.well_formed st
  if b
  then
    let i := Slice.len proof
    let i1 ← form.Layout.most_proof st.numbers.layout
    if i > i1
    then ok none
    else
      let r ← glaze_proof.pack.Reader.new proof
      let s ← lift (Array.to_slice st.context)
      let (m, r1) ← relation.read st.numbers.layout s r
      let s1 := alloc.vec.Vec.deref m.z
      let b1 ← short.bounded st.numbers.layout.test s1
      if b1
      then
        let t ← relation.opening st m
        let s2 := alloc.vec.Vec.deref m.masked
        let (t1, s3) ← relation.with_mask t s2
        let (v, _) ← short.matrix st.numbers.layout.test s3
        let s4 := alloc.vec.Vec.deref v
        let (o, _) ← relation.accept st m t1 s4 r1
        ok o
      else ok none
  else ok none

end glaze_joined
