-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProver.Types
import Rust.GlazeProver.Funs.Poly
import Rust.GlazeProver.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- [glaze_proof::lppc::{glaze_proof::lppc::Frame}::row_poly]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.Frame.row_poly
  (self : lppc.Frame) (entries : Slice field.Fp) (random : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len entries
  let i1 := Slice.len random
  let i2 ← i + i1
  let v := alloc.vec.Vec.with_capacity field.Fp i2
  let v1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let v3 ←
    alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v2 entries
  let v4 := deref_mut_back v3
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) v4
  let v6 ←
    alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v5 random
  let v7 := deref_mut_back1 v6
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) v7
  let s := alloc.vec.Vec.deref v8
  poly.Interp.coeffs self.rows s

/-- [glaze_proof::lppc::{glaze_proof::lppc::Frame}::row_poly_public]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.Frame.row_poly_public
  (self : lppc.Frame) (entries : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let v ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone entries
  let i ← self.s + self.lp
  let v1 ← alloc.vec.Vec.resize field.Fp.Insts.CoreCloneClone v i field.Fp.ZERO
  let s := alloc.vec.Vec.deref v1
  poly.Interp.coeffs self.rows s

/-- [glaze_proof::lppc::on_domain]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.on_domain
  (p : Slice field.Fp) (size : Std.Usize) (w : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let a ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO size
  let i := Slice.len p
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) a { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice field.Fp.Insts.CoreMarkerCopy s p
  let a1 := index_mut_back s1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a1)
  let s3 ← poly.ntt s2 w
  ok (deref_mut_back s3)

/-- [glaze_proof::lppc::spread]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.spread_loop.body
  (fr : lppc.Frame) (rows : Slice (alloc.vec.Vec field.Fp)) (size : Std.Usize)
  (w : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let v ← Slice.index_usize rows r
    let s := alloc.vec.Vec.deref v
    let v1 ← poly.Interp.coeffs fr.omega s
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← lppc.on_domain s1 size w
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, out1))

/-- [glaze_proof::lppc::spread]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.spread_loop
  (iter : core.ops.range.Range Std.Usize) (fr : lppc.Frame)
  (rows : Slice (alloc.vec.Vec field.Fp)) (size : Std.Usize) (w : field.Fp)
  (out : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, out1) => lppc.spread_loop.body fr rows size w iter1 out1)
    (iter, out)

/-- [glaze_proof::lppc::spread]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.spread
  (fr : lppc.Frame) (rows : Slice (alloc.vec.Vec field.Fp)) (size : Std.Usize)
  (w : field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len rows
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i
  let i1 := Slice.len rows
  lppc.spread_loop { start := 0#usize, «end» := i1 } fr rows size w out

/-- [glaze_proof::lppc::across]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.across_loop.body
  (rows : Slice (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (values : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (acc : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some r =>
    let v ← Slice.index_usize rows r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v x
    let f1 ← Slice.index_usize values r
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let acc1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign acc f2
    ok (cont (iter1, acc1))

/-- [glaze_proof::lppc::across]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.across_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (values : Slice field.Fp) (acc : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, acc1) => lppc.across_loop.body rows x values iter1 acc1)
    (iter, acc)

/-- [glaze_proof::lppc::across]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.across
  (rows : Slice (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (values : Slice field.Fp) :
  Result field.Fp
  := do
  let i := Slice.len values
  lppc.across_loop { start := 0#usize, «end» := i } rows x values field.Fp.ZERO

/-- [glaze_proof::lppc::add_mask]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.add_mask_loop.body
  (m : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (q : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some i =>
    let (f, index_mut_back) ← Slice.index_mut_usize q i
    let i1 := Slice.len m
    if i < i1
    then
      let f1 ← Slice.index_usize m i
      let f2 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
      let s := index_mut_back f2
      ok (cont (iter1, s))
    else
      let f1 ←
        field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f field.Fp.ZERO
      let s := index_mut_back f1
      ok (cont (iter1, s))

/-- [glaze_proof::lppc::add_mask]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (q : Slice field.Fp)
  (m : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, q1) => lppc.add_mask_loop.body m iter1 q1)
    (iter, q)

/-- [glaze_proof::lppc::add_mask]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.add_mask
  (q : Slice field.Fp) (m : Slice field.Fp) : Result (Slice field.Fp) := do
  let i := Slice.len q
  lppc.add_mask_loop { start := 0#usize, «end» := i } q m

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.read_loop0.body
  (evals : Slice (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (point : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some r =>
    let v ← Slice.index_usize evals r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v x
    let s ← Slice.update point r f
    ok (cont (iter1, s))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.read_loop0
  (iter : core.ops.range.Range Std.Usize)
  (evals : Slice (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (point : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, point1) => lppc.System.read_loop0.body evals x iter1 point1)
    (iter, point)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]: loop body 1:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.read_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec lppc.Parallel)
  (v1 : alloc.vec.Vec lppc.Global) (v2 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (point : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (par : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done par)
  | some j =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lppc.Parallel)
        v j
    let f ←
      lppc.System.parallel_at
        { s := i, rows := i1, parallel := v, global := v1, pairs := v2 } p
        point
    let s ← Slice.update par j f
    ok (cont (iter1, s))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]: loop 1:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.read_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec lppc.Parallel) (v1 : alloc.vec.Vec lppc.Global)
  (v2 : alloc.vec.Vec (Std.Usize × Std.Usize)) (point : Slice field.Fp)
  (par : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, par1) => lppc.System.read_loop1.body i i1 v v1 v2 point iter1
      par1)
    (iter, par)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]: loop body 2:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.read_loop2.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (point : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (prods : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done prods)
  | some i =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i
    let f ← Slice.index_usize point a
    let f1 ← Slice.index_usize point b
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let s ← Slice.update prods i f2
    ok (cont (iter1, s))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]: loop 2:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.read_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (point : Slice field.Fp)
  (prods : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, prods1) => lppc.System.read_loop2.body v point iter1 prods1)
    (iter, prods)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::read]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.read
  (self : lppc.System) (evals : Slice (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (point : Slice field.Fp) (par : Slice field.Fp) (prods : Slice field.Fp) :
  Result ((Slice field.Fp) × (Slice field.Fp) × (Slice field.Fp))
  := do
  let point1 ←
    lppc.System.read_loop0 { start := 0#usize, «end» := self.rows } evals x
      point
  let i := alloc.vec.Vec.len self.parallel
  let par1 ←
    lppc.System.read_loop1 { start := 0#usize, «end» := i } self.s self.rows
      self.parallel self.global self.pairs point1 par
  let i1 := alloc.vec.Vec.len self.pairs
  let prods1 ←
    lppc.System.read_loop2 { start := 0#usize, «end» := i1 } self.pairs point1
      prods
  ok (point1, par1, prods1)

/-- [glaze_proof::lppc::quotients]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.quotients
  (fr : lppc.Frame) (f : Slice field.Fp) (gl : Slice field.Fp) (w : field.Fp)
  (m1 : Slice field.Fp) (m2 : Slice field.Fp) :
  Result (((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fp)) × (Slice
    field.Fp) × (Slice field.Fp))
  := do
  let f1 ← poly.intt f w
  let gl1 ← poly.intt gl w
  let i ← lppc.DEGREE * fr.dw
  let i1 ← i + 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) f1 { «end» := i1 }
  let s1 := alloc.vec.Vec.deref fr.vanish
  let (q1, rest) ← poly.div_rem s s1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) rest
  core.mem.drop z
  let i2 ← fr.d1 + 1#usize
  let q11 ←
    alloc.vec.Vec.resize field.Fp.Insts.CoreCloneClone q1 i2 field.Fp.ZERO
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut q11)
  let s3 ← lppc.add_mask s2 m1
  let i3 ← fr.dgl + 1#usize
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) gl1 { «end» := i3 }
  let v ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s4
  let r2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) r2
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v1)
  let s6 ← lppc.add_mask s5 m2
  let q12 := deref_mut_back s3
  let v2 := deref_mut_back2 s6
  let r21 := deref_mut_back1 v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) r21
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.Fp) v3 { start := 1#usize }
  let v4 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s7
  ok ((q12, v4), f1, gl1)

/-- [glaze_proof::lppc::prove]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.prove_loop0.body
  (polys : Slice (alloc.vec.Vec field.Fp)) (size : Std.Usize) (w : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (evals : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done evals)
  | some r =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) evals
    let v1 ← Slice.index_usize polys r
    let s := alloc.vec.Vec.deref v1
    let v2 ← lppc.on_domain s size w
    let v3 ← alloc.vec.Vec.push v v2
    let evals1 := deref_mut_back v3
    ok (cont (iter1, evals1))

/-- [glaze_proof::lppc::prove]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.prove_loop0
  (iter : core.ops.range.Range Std.Usize)
  (polys : Slice (alloc.vec.Vec field.Fp)) (size : Std.Usize) (w : field.Fp)
  (evals : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, evals1) => lppc.prove_loop0.body polys size w iter1 evals1)
    (iter, evals)

/-- [glaze_proof::lppc::prove]: loop body 1:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.prove_loop1.body
  (sys : lppc.System) (i : Std.Usize) (i1 : Std.Usize) (i2 : poly.Interp)
  (i3 : poly.Interp) (v : alloc.vec.Vec field.Fp) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (gamma : Slice (alloc.vec.Vec field.Fp))
  (size : Std.Usize) (w : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (lin_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (quad_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))) ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    field.Fp))) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lin_e, quad_e))
  | some k =>
    let v1 ← Slice.index_usize gamma k
    let s := alloc.vec.Vec.deref v1
    let (lin, quad) ← lppc.System.weights sys s
    let s1 := alloc.vec.Vec.deref lin
    let v2 ←
      lppc.spread
        {
          s := i,
          lp := i1,
          rows := i2,
          omega := i3,
          vanish := v,
          dw := i4,
          d1 := i5,
          dgl := i6
        } s1 size w
    let lin_e1 ← alloc.vec.Vec.push lin_e v2
    let s2 := alloc.vec.Vec.deref quad
    let v3 ←
      lppc.spread
        {
          s := i,
          lp := i1,
          rows := i2,
          omega := i3,
          vanish := v,
          dw := i4,
          d1 := i5,
          dgl := i6
        } s2 size w
    let quad_e1 ← alloc.vec.Vec.push quad_e v3
    ok (cont (iter1, lin_e1, quad_e1))

/-- [glaze_proof::lppc::prove]: loop 1:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (sys : lppc.System) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : poly.Interp) (i3 : poly.Interp)
  (v : alloc.vec.Vec field.Fp) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (gamma : Slice (alloc.vec.Vec field.Fp)) (size : Std.Usize)
  (w : field.Fp)
  (lin_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (quad_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  loop
    (fun (iter1, lin_e1, quad_e1) => lppc.prove_loop1.body sys i i1 i2 i3 v i4
      i5 i6 gamma size w iter1 lin_e1 quad_e1)
    (iter, lin_e, quad_e)

/-- [glaze_proof::lppc::prove]: loop body 3:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.prove_loop2_loop0.body
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (lin_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (quad_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (point : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (par : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (prods : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (fs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (gls : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) ((zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fs, gls))
  | some k =>
    let v ← Slice.index_usize gamma k
    let s := alloc.vec.Vec.deref v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) par
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) par
    let i := alloc.vec.Vec.len v2
    let f ← poly.dot s s1 i
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) fs
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) v3 k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v4 x
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec field.Fp))) lin_e k
    let s2 := alloc.vec.Vec.deref v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) point
    let s3 := alloc.vec.Vec.deref v6
    let f1 ← lppc.across s2 x s3
    let v7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec field.Fp))) quad_e k
    let s4 := alloc.vec.Vec.deref v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) prods
    let s5 := alloc.vec.Vec.deref v8
    let f2 ← lppc.across s4 x s5
    let f3 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f2
    let (v9, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) gls
    let (v10, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) v9 k
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v10 x
    let v11 := index_mut_back3 f3
    let v12 := index_mut_back2 v11
    let gls1 := deref_mut_back1 v12
    let v13 := index_mut_back1 f
    let v14 := index_mut_back v13
    let fs1 := deref_mut_back v14
    ok (cont (iter1, fs1, gls1))

/-- [glaze_proof::lppc::prove]: loop 3:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.prove_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (lin_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (quad_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (fs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (gls : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (point : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (par : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (prods : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) (x : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  loop
    (fun (iter1, fs1, gls1) => lppc.prove_loop2_loop0.body gamma lin_e quad_e
      point par prods x iter1 fs1 gls1)
    (iter, fs, gls)

/-- [glaze_proof::lppc::prove]: loop body 2:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.prove_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec lppc.Parallel)
  (v1 : alloc.vec.Vec lppc.Global) (v2 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (evals : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (reps : Std.Usize)
  (lin_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (quad_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (iter : core.ops.range.Range Std.Usize)
  (fs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (gls : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (point : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (par : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (prods : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fp)) × (zeroize.Zeroizing (alloc.vec.Vec field.Fp)) ×
    (zeroize.Zeroizing (alloc.vec.Vec field.Fp))) ((zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fs, gls))
  | some x =>
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) evals
    let s := alloc.vec.Vec.deref v3
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) point
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) par
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let (v6, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) prods
    let (s3, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v6)
    let (s4, s5, s6) ←
      lppc.System.read
        { s := i, rows := i1, parallel := v, global := v1, pairs := v2 } s x s1
        s2 s3
    let v7 := deref_mut_back5 s6
    let prods1 := deref_mut_back4 v7
    let v8 := deref_mut_back3 s5
    let par1 := deref_mut_back2 v8
    let v9 := deref_mut_back1 s4
    let point1 := deref_mut_back v9
    let (fs1, gls1) ←
      lppc.prove_loop2_loop0 { start := 0#usize, «end» := reps } gamma lin_e
        quad_e fs gls point1 par1 prods1 x
    ok (cont (iter1, fs1, gls1, point1, par1, prods1))

/-- [glaze_proof::lppc::prove]: loop 2:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.prove_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec lppc.Parallel) (v1 : alloc.vec.Vec lppc.Global)
  (v2 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (evals : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (reps : Std.Usize)
  (lin_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (quad_e : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (fs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (gls : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (point : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (par : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (prods : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  loop
    (fun (iter1, fs1, gls1, point1, par1, prods1) => lppc.prove_loop2.body i i1
      v v1 v2 gamma evals reps lin_e quad_e iter1 fs1 gls1 point1 par1 prods1)
    (iter, fs, gls, point, par, prods)

/-- [glaze_proof::lppc::prove]: loop body 4:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.prove_loop3.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : poly.Interp) (i3 : poly.Interp)
  (v : alloc.vec.Vec field.Fp) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (m1 : Slice (alloc.vec.Vec field.Fp))
  (m2 : Slice (alloc.vec.Vec field.Fp)) (w : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (fs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (gls : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (q1s : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (q2s : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (alloc.vec.Vec
    field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ((alloc.vec.Vec
    (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (q1s, q2s))
  | some k =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) fs
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) v1 k
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (v3, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) gls
    let (v4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) v3 k
    let (s1, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let v5 ← Slice.index_usize m1 k
    let s2 := alloc.vec.Vec.deref v5
    let v6 ← Slice.index_usize m2 k
    let s3 := alloc.vec.Vec.deref v6
    let ((q1, q2), s4, s5) ←
      lppc.quotients
        {
          s := i,
          lp := i1,
          rows := i2,
          omega := i3,
          vanish := v,
          dw := i4,
          d1 := i5,
          dgl := i6
        } s s1 w s2 s3
    let q1s1 ← alloc.vec.Vec.push q1s q1
    let q2s1 ← alloc.vec.Vec.push q2s q2
    let v7 := deref_mut_back3 s5
    let v8 := index_mut_back1 v7
    let gls1 := deref_mut_back2 v8
    let v9 := deref_mut_back1 s4
    let v10 := index_mut_back v9
    let fs1 := deref_mut_back v10
    ok (cont (iter1, fs1, gls1, q1s1, q2s1))

/-- [glaze_proof::lppc::prove]: loop 4:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.prove_loop3
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : poly.Interp) (i3 : poly.Interp) (v : alloc.vec.Vec field.Fp)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (m1 : Slice (alloc.vec.Vec field.Fp)) (m2 : Slice (alloc.vec.Vec field.Fp))
  (w : field.Fp)
  (fs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (gls : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (q1s : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (q2s : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, fs1, gls1, q1s1, q2s1) => lppc.prove_loop3.body i i1 i2 i3 v
      i4 i5 i6 m1 m2 w iter1 fs1 gls1 q1s1 q2s1)
    (iter, fs, gls, q1s, q2s)

/-- [glaze_proof::lppc::prove]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.prove
  (sys : lppc.System) (fr : lppc.Frame)
  (polys : Slice (alloc.vec.Vec field.Fp))
  (m1 : Slice (alloc.vec.Vec field.Fp)) (m2 : Slice (alloc.vec.Vec field.Fp))
  (gamma : Slice (alloc.vec.Vec field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))
  := do
  let i ← lppc.DEGREE * fr.dw
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i fr.dgl
  let i2 ← lift (core.num.Usize.saturating_add i1 1#usize)
  let size ← core.num.Usize.next_power_of_two i2
  let w ← field.Fp.root_of_unity size
  let i3 := Slice.len polys
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i3
  let evals ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  let i4 := Slice.len polys
  let evals1 ←
    lppc.prove_loop0 { start := 0#usize, «end» := i4 } polys size w evals
  let reps := Slice.len gamma
  let lin_e :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec field.Fp)) reps
  let quad_e :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec field.Fp)) reps
  let (lin_e1, quad_e1) ←
    lppc.prove_loop1 { start := 0#usize, «end» := reps } sys fr.s fr.lp 
      fr.rows fr.omega fr.vanish fr.dw fr.d1 fr.dgl gamma size w lin_e quad_e
  let v1 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO size
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v1 reps
  let fs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v2
  let v3 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO size
  let v4 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v3 reps
  let gls ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v4
  let v5 ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO sys.rows
  let point ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v5
  let i5 := alloc.vec.Vec.len sys.parallel
  let v6 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i5
  let par ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v6
  let i6 := alloc.vec.Vec.len sys.pairs
  let v7 ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i6
  let prods ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v7
  let (fs1, gls1) ←
    lppc.prove_loop2 { start := 0#usize, «end» := size } sys.s sys.rows
      sys.parallel sys.global sys.pairs gamma evals1 reps lin_e1 quad_e1 fs gls
      point par prods
  let q1s := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) reps
  let q2s := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) reps
  lppc.prove_loop3 { start := 0#usize, «end» := reps } fr.s fr.lp fr.rows
    fr.omega fr.vanish fr.dw fr.d1 fr.dgl m1 m2 w fs1 gls1 q1s q2s

end glaze_proof
