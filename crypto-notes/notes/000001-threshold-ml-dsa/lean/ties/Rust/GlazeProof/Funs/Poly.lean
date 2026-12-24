-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::poly::dot]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.dot_loop.body
  (a : Slice field.Fp) (b : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (acc : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let f ← Slice.index_usize a i
    let f1 ← Slice.index_usize b i
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let acc1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign acc f2
    ok (cont (iter1, acc1))

/-- [glaze_proof::poly::dot]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp)
  (b : Slice field.Fp) (acc : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, acc1) => poly.dot_loop.body a b iter1 acc1)
    (iter, acc)

/-- [glaze_proof::poly::dot]:
    Source: 'glaze/proof/src/poly.rs' -/
@[reducible]
def _root_.glaze_proof.poly.dot
  (a : Slice field.Fp) (b : Slice field.Fp) (n : Std.Usize) :
  Result field.Fp
  := do
  poly.dot_loop { start := 0#usize, «end» := n } a b field.Fp.ZERO

/-- [glaze_proof::poly::small_points]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.small_points_loop.body
  (start : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← start + 1#u64
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i1 + i2
    let f ← field.Fp.new i3
    let v1 ← alloc.vec.Vec.push v f
    ok (cont (iter1, v1))

/-- [glaze_proof::poly::small_points]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.small_points_loop
  (iter : core.ops.range.Range Std.Usize) (start : Std.U64)
  (v : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, v1) => poly.small_points_loop.body start iter1 v1)
    (iter, v)

/-- [glaze_proof::poly::small_points]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.small_points
  (start : Std.U64) (n : Std.Usize) : Result (alloc.vec.Vec field.Fp) := do
  let v := alloc.vec.Vec.with_capacity field.Fp n
  poly.small_points_loop { start := 0#usize, «end» := n } start v

/-- [glaze_proof::poly::scaled]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.scaled_loop.body
  (a : Slice field.Fp) (d : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize a i
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f d
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [glaze_proof::poly::scaled]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp) (d : field.Fp)
  (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => poly.scaled_loop.body a d iter1 out1)
    (iter, out)

/-- [glaze_proof::poly::scaled]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.scaled
  (a : Slice field.Fp) (d : field.Fp) : Result (alloc.vec.Vec field.Fp) := do
  let i := Slice.len a
  let out := alloc.vec.Vec.with_capacity field.Fp i
  let i1 := Slice.len a
  poly.scaled_loop { start := 0#usize, «end» := i1 } a d out

/-- [glaze_proof::poly::over_root]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.over_root_loop.body
  (c : Slice field.Fp) (p : field.Fp) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (q : alloc.vec.Vec field.Fp)
  (carry : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × field.Fp) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some j =>
    let i ← n - 1#usize
    let k ← i - j
    let i1 ← k + 1#usize
    let f ← Slice.index_usize c i1
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul carry p
    let carry1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        q k
    let q1 := index_mut_back carry1
    ok (cont (iter1, q1, carry1))

/-- [glaze_proof::poly::over_root]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.over_root_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice field.Fp) (p : field.Fp)
  (n : Std.Usize) (q : alloc.vec.Vec field.Fp) (carry : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, q1, carry1) => poly.over_root_loop.body c p n iter1 q1 carry1)
    (iter, q, carry)

/-- [glaze_proof::poly::over_root]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.over_root
  (c : Slice field.Fp) (p : field.Fp) (n : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let q ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO n
  poly.over_root_loop { start := 0#usize, «end» := n } c p n q field.Fp.ZERO

/-- [glaze_proof::poly::times_root]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.times_root_loop.body
  (c : Slice field.Fp) (p : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec field.Fp) (below : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × field.Fp) ((alloc.vec.Vec field.Fp) × field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (next, below))
  | some i =>
    let f ← Slice.index_usize c i
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f p
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub below f1
    let next1 ← alloc.vec.Vec.push next f2
    let below1 ← Slice.index_usize c i
    ok (cont (iter1, next1, below1))

/-- [glaze_proof::poly::times_root]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.times_root_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice field.Fp) (p : field.Fp)
  (next : alloc.vec.Vec field.Fp) (below : field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × field.Fp)
  := do
  loop
    (fun (iter1, next1, below1) => poly.times_root_loop.body c p iter1 next1
      below1)
    (iter, next, below)

/-- [glaze_proof::poly::times_root]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.times_root
  (c : Slice field.Fp) (p : field.Fp) : Result (alloc.vec.Vec field.Fp) := do
  let i := Slice.len c
  let i1 ← i + 1#usize
  let next := alloc.vec.Vec.with_capacity field.Fp i1
  let i2 := Slice.len c
  let (next1, below) ←
    poly.times_root_loop { start := 0#usize, «end» := i2 } c p next
      field.Fp.ZERO
  alloc.vec.Vec.push next1 below

/-- [glaze_proof::poly::from_roots]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.from_roots_loop.body
  (points : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (c : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let s := alloc.vec.Vec.deref c
    let f ← Slice.index_usize points k
    let c1 ← poly.times_root s f
    ok (cont (iter1, c1))

/-- [glaze_proof::poly::from_roots]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.from_roots_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice field.Fp)
  (c : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, c1) => poly.from_roots_loop.body points iter1 c1)
    (iter, c)

/-- [glaze_proof::poly::from_roots]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.from_roots
  (points : Slice field.Fp) : Result (alloc.vec.Vec field.Fp) := do
  let c ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ONE 1#usize
  let i := Slice.len points
  poly.from_roots_loop { start := 0#usize, «end» := i } points c

/-- [glaze_proof::poly::eval]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.eval_loop.body
  (c : Slice field.Fp) (x : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (acc : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some j =>
    let f ← field.Fp.Insts.CoreOpsArithMulFpFp.mul acc x
    let i := Slice.len c
    let i1 ← i - 1#usize
    let i2 ← i1 - j
    let f1 ← Slice.index_usize c i2
    let acc1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    ok (cont (iter1, acc1))

/-- [glaze_proof::poly::eval]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.eval_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice field.Fp) (x : field.Fp)
  (acc : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, acc1) => poly.eval_loop.body c x iter1 acc1)
    (iter, acc)

/-- [glaze_proof::poly::eval]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.eval (c : Slice field.Fp) (x : field.Fp) : Result field.Fp := do
  let i := Slice.len c
  poly.eval_loop { start := 0#usize, «end» := i } c x field.Fp.ZERO

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::new]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.Interp.new_loop0.body
  (points : alloc.vec.Vec field.Fp) (n : Std.Usize)
  (master : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (basis : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (denominator : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec field.Fp)) ((alloc.vec.Vec
    (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (basis, denominator))
  | some i =>
    let s := alloc.vec.Vec.deref master
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        points i
    let q ← poly.over_root s f n
    let s1 := alloc.vec.Vec.deref q
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        points i
    let f2 ← poly.eval s1 f1
    let denominator1 ← alloc.vec.Vec.push denominator f2
    let basis1 ← alloc.vec.Vec.push basis q
    ok (cont (iter1, basis1, denominator1))

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::new]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.Interp.new_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec field.Fp)
  (n : Std.Usize) (master : alloc.vec.Vec field.Fp)
  (basis : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (denominator : alloc.vec.Vec field.Fp) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, basis1, denominator1) => poly.Interp.new_loop0.body points n
      master iter1 basis1 denominator1)
    (iter, basis, denominator)

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::new]: loop body 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.Interp.new_loop1.body
  (denominator : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (basis : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done basis)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) basis i
    let s := alloc.vec.Vec.deref v
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        denominator i
    let v1 ← poly.scaled s f
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) basis i
    let basis1 := index_mut_back v1
    ok (cont (iter1, basis1))

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::new]: loop 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.Interp.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (basis : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (denominator : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, basis1) => poly.Interp.new_loop1.body denominator iter1
      basis1)
    (iter, basis)

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::new]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.Interp.new
  (points : alloc.vec.Vec field.Fp) : Result poly.Interp := do
  let n := alloc.vec.Vec.len points
  let s := alloc.vec.Vec.deref points
  let master ← poly.from_roots s
  let basis := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) n
  let denominator := alloc.vec.Vec.with_capacity field.Fp n
  let (basis1, denominator1) ←
    poly.Interp.new_loop0 { start := 0#usize, «end» := n } points n master
      basis denominator
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut denominator1)
  let s2 ← field.batch_inverse s1
  let denominator2 := deref_mut_back s2
  let basis2 ←
    poly.Interp.new_loop1 { start := 0#usize, «end» := n } basis1 denominator2
  ok { points, basis := basis2, master, denominator := denominator2 }

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::weights]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.Interp.weights_loop0.body
  (v : alloc.vec.Vec field.Fp) (x : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (diff : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i
    let f1 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub x f
    let diff1 ← alloc.vec.Vec.push diff f1
    ok (cont (iter1, diff1))

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::weights]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.Interp.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fp)
  (x : field.Fp) (diff : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, diff1) => poly.Interp.weights_loop0.body v x iter1 diff1)
    (iter, diff)

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::weights]: loop body 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.poly.Interp.weights_loop1.body
  (v : alloc.vec.Vec field.Fp) (diff : alloc.vec.Vec field.Fp) (m : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) diff
        i
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul m f
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i
    let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let w1 ← alloc.vec.Vec.push w f3
    ok (cont (iter1, w1))

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::weights]: loop 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_proof.poly.Interp.weights_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fp)
  (diff : alloc.vec.Vec field.Fp) (m : field.Fp) (w : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, w1) => poly.Interp.weights_loop1.body v diff m iter1 w1)
    (iter, w)

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::weights]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_proof.poly.Interp.weights
  (self : poly.Interp) (x : field.Fp) : Result (alloc.vec.Vec field.Fp) := do
  let n := alloc.vec.Vec.len self.points
  let diff := alloc.vec.Vec.with_capacity field.Fp n
  let diff1 ←
    poly.Interp.weights_loop0 { start := 0#usize, «end» := n } self.points x
      diff
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut diff1)
  let s1 ← field.batch_inverse s
  let s2 := alloc.vec.Vec.deref self.master
  let m ← poly.eval s2 x
  let w := alloc.vec.Vec.with_capacity field.Fp n
  let diff2 := deref_mut_back s1
  poly.Interp.weights_loop1 { start := 0#usize, «end» := n } self.denominator
    diff2 m w

end glaze_proof
