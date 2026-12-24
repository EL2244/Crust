-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.Field
import Rust.GlazeProof.Funs.Poly
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::lppc::{impl core::default::Default for glaze_proof::lppc::Global}::default]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.Global.Insts.CoreDefaultDefault.default : Result lppc.Global := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      field.Fp)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      Std.Usize × field.Fp)
  let f ← field.Fp.Insts.CoreDefaultDefault.default
  ok { lin := v, quad := v1, target := f }

/-- [glaze_proof::lppc::DEGREE]
    Source: 'glaze/proof/src/lppc.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.lppc.DEGREE : Std.Usize := 9#usize

/-- [glaze_proof::lppc::digit_poly]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.digit_poly (x : field.Fp) : Result field.Fp := do
  let x2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul x x
  let f ← field.Fp.new 1#u64
  let f1 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub x2 f
  let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul x f1
  let f3 ← field.Fp.new 4#u64
  let f4 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub x2 f3
  let f5 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f4
  let f6 ← field.Fp.new 9#u64
  let f7 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub x2 f6
  let f8 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f5 f7
  let f9 ← field.Fp.new 16#u64
  let f10 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub x2 f9
  field.Fp.Insts.CoreOpsArithMulFpFp.mul f8 f10

/-- [glaze_proof::lppc::place_of]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.place_of_loop.body
  (pairs : Slice (Std.Usize × Std.Usize)) (a : Std.Usize) (b : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 := Slice.len pairs
  if i < i1
  then
    let (i2, _) ← Slice.index_usize pairs i
    if i2 != a
    then let i3 ← i + 1#usize
         ok (cont i3)
    else
      let (_, i3) ← Slice.index_usize pairs i
      if i3 != b
      then let i4 ← i + 1#usize
           ok (cont i4)
      else ok (done i)
  else ok (done i)

/-- [glaze_proof::lppc::place_of]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.place_of_loop
  (pairs : Slice (Std.Usize × Std.Usize)) (a : Std.Usize) (b : Std.Usize)
  (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => lppc.place_of_loop.body pairs a b i1)
    i

/-- [glaze_proof::lppc::place_of]:
    Source: 'glaze/proof/src/lppc.rs' -/
@[reducible]
def _root_.glaze_proof.lppc.place_of
  (pairs : Slice (Std.Usize × Std.Usize)) (a : Std.Usize) (b : Std.Usize) :
  Result Std.Usize
  := do
  lppc.place_of_loop pairs a b 0#usize

/-- [glaze_proof::lppc::add_pairs]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.add_pairs_loop.body
  (quad : Slice (Std.Usize × Std.Usize × Std.Usize × field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some t =>
    let term ← Slice.index_usize quad t
    let s := alloc.vec.Vec.deref pairs
    let (i, i1, _, _) := term
    let i2 ← lppc.place_of s i i1
    let i3 := alloc.vec.Vec.len pairs
    if i2 = i3
    then
      let pairs1 ← alloc.vec.Vec.push pairs (i, i1)
      ok (cont (iter1, pairs1))
    else ok (cont (iter1, pairs))

/-- [glaze_proof::lppc::add_pairs]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.add_pairs_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (quad : Slice (Std.Usize × Std.Usize × Std.Usize × field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => lppc.add_pairs_loop.body quad iter1 pairs1)
    (iter, pairs)

/-- [glaze_proof::lppc::add_pairs]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.add_pairs
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (quad : Slice (Std.Usize × Std.Usize × Std.Usize × field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len quad
  lppc.add_pairs_loop { start := 0#usize, «end» := i } pairs quad

/-- [glaze_proof::lppc::add_lin]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.add_lin_loop.body
  (terms : Slice (Std.Usize × Std.Usize × field.Fp)) (w : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (lin : Slice (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp))) (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lin)
  | some t =>
    let (i, i1, f) ← Slice.index_usize terms t
    let (v, index_mut_back) ← Slice.index_mut_usize lin i
    let (f1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i1
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul w f
    let f3 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f1 f2
    let v1 := index_mut_back1 f3
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [glaze_proof::lppc::add_lin]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.add_lin_loop
  (iter : core.ops.range.Range Std.Usize)
  (lin : Slice (alloc.vec.Vec field.Fp))
  (terms : Slice (Std.Usize × Std.Usize × field.Fp)) (w : field.Fp) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, lin1) => lppc.add_lin_loop.body terms w iter1 lin1)
    (iter, lin)

/-- [glaze_proof::lppc::add_lin]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.add_lin
  (lin : Slice (alloc.vec.Vec field.Fp))
  (terms : Slice (Std.Usize × Std.Usize × field.Fp)) (w : field.Fp) :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len terms
  lppc.add_lin_loop { start := 0#usize, «end» := i } lin terms w

/-- [glaze_proof::lppc::add_quad]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.add_quad_loop.body
  (pairs : Slice (Std.Usize × Std.Usize))
  (terms : Slice (Std.Usize × Std.Usize × Std.Usize × field.Fp)) (w : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (quad : Slice (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp))) (Slice (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done quad)
  | some t =>
    let (i, i1, i2, f) ← Slice.index_usize terms t
    let i3 ← lppc.place_of pairs i i1
    let (v, index_mut_back) ← Slice.index_mut_usize quad i3
    let (f1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i2
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul w f
    let f3 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f1 f2
    let v1 := index_mut_back1 f3
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [glaze_proof::lppc::add_quad]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.add_quad_loop
  (iter : core.ops.range.Range Std.Usize)
  (quad : Slice (alloc.vec.Vec field.Fp))
  (pairs : Slice (Std.Usize × Std.Usize))
  (terms : Slice (Std.Usize × Std.Usize × Std.Usize × field.Fp)) (w : field.Fp)
  :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, quad1) => lppc.add_quad_loop.body pairs terms w iter1 quad1)
    (iter, quad)

/-- [glaze_proof::lppc::add_quad]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.add_quad
  (quad : Slice (alloc.vec.Vec field.Fp))
  (pairs : Slice (Std.Usize × Std.Usize))
  (terms : Slice (Std.Usize × Std.Usize × Std.Usize × field.Fp)) (w : field.Fp)
  :
  Result (Slice (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len terms
  lppc.add_quad_loop { start := 0#usize, «end» := i } quad pairs terms w

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::new]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.new_loop.body
  (global : alloc.vec.Vec lppc.Global) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some j =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lppc.Global)
        global j
    let s := alloc.vec.Vec.deref g.quad
    let pairs1 ← lppc.add_pairs pairs s
    ok (cont (iter1, pairs1))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::new]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.new_loop
  (iter : core.ops.range.Range Std.Usize) (global : alloc.vec.Vec lppc.Global)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => lppc.System.new_loop.body global iter1 pairs1)
    (iter, pairs)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::new]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.new
  (s : Std.Usize) (rows : Std.Usize) (parallel : alloc.vec.Vec lppc.Parallel)
  (global : alloc.vec.Vec lppc.Global) :
  Result lppc.System
  := do
  let i := alloc.vec.Vec.len global
  let pairs ←
    lppc.System.new_loop { start := 0#usize, «end» := i } global
      (alloc.vec.Vec.new (Std.Usize × Std.Usize))
  ok { s, rows, parallel, global, pairs }

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::parallel_at]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.parallel_at
  (self : lppc.System) (c : lppc.Parallel) (p : Slice field.Fp) :
  Result field.Fp
  := do
  match c with
  | lppc.Parallel.Digit r => let f ← Slice.index_usize p r
                             lppc.digit_poly f
  | lppc.Parallel.Bit r =>
    let f ← Slice.index_usize p r
    let f1 ← Slice.index_usize p r
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 field.Fp.ONE
    field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
  | lppc.Parallel.Off a b =>
    let f ← Slice.index_usize p a
    let f1 ← Slice.index_usize p b
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub field.Fp.ONE f1
    field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::weights]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.weights_loop.body
  (v : alloc.vec.Vec lppc.Global) (v1 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (gamma : Slice field.Fp) (m1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lin : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (quad : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
    ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lin, quad))
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut lin)
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lppc.Global) v
        j
    let s1 := alloc.vec.Vec.deref g.lin
    let i ← m1 + j
    let f ← Slice.index_usize gamma i
    let s2 ← lppc.add_lin s s1 f
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut quad)
    let s4 := alloc.vec.Vec.deref v1
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lppc.Global) v
        j
    let s5 := alloc.vec.Vec.deref g1.quad
    let i1 ← m1 + j
    let f1 ← Slice.index_usize gamma i1
    let s6 ← lppc.add_quad s3 s4 s5 f1
    let quad1 := deref_mut_back1 s6
    let lin1 := deref_mut_back s2
    ok (cont (iter1, lin1, quad1))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::weights]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.weights_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec lppc.Global)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize)) (gamma : Slice field.Fp)
  (m1 : Std.Usize) (lin : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (quad : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, lin1, quad1) => lppc.System.weights_loop.body v v1 gamma m1
      iter1 lin1 quad1)
    (iter, lin, quad)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::weights]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.weights
  (self : lppc.System) (gamma : Slice field.Fp) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))
  := do
  let m1 := alloc.vec.Vec.len self.parallel
  let v ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO self.s
  let lin ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v self.rows
  let v1 ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO self.s
  let i := alloc.vec.Vec.len self.pairs
  let quad ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v1 i
  let i1 := alloc.vec.Vec.len self.global
  lppc.System.weights_loop { start := 0#usize, «end» := i1 } self.global
    self.pairs gamma m1 lin quad

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::target]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.target_loop.body
  (v : alloc.vec.Vec lppc.Global) (gamma : Slice field.Fp) (m1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let i ← m1 + j
    let f ← Slice.index_usize gamma i
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lppc.Global) v
        j
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f g.target
    let t1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign t f1
    ok (cont (iter1, t1))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::target]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.target_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec lppc.Global)
  (gamma : Slice field.Fp) (m1 : Std.Usize) (t : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, t1) => lppc.System.target_loop.body v gamma m1 iter1 t1)
    (iter, t)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::target]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.target
  (self : lppc.System) (gamma : Slice field.Fp) : Result field.Fp := do
  let m1 := alloc.vec.Vec.len self.parallel
  let i := alloc.vec.Vec.len self.global
  lppc.System.target_loop { start := 0#usize, «end» := i } self.global gamma m1
    field.Fp.ZERO

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::parallel_sum]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.parallel_sum_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec lppc.Parallel)
  (v1 : alloc.vec.Vec lppc.Global) (v2 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (gamma : Slice field.Fp) (p : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (f : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some j =>
    let f1 ← Slice.index_usize gamma j
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lppc.Parallel)
        v j
    let f2 ←
      lppc.System.parallel_at
        { s := i, rows := i1, parallel := v, global := v1, pairs := v2 } p1 p
    let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
    ok (cont (iter1, f4))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::parallel_sum]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.parallel_sum_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec lppc.Parallel) (v1 : alloc.vec.Vec lppc.Global)
  (v2 : alloc.vec.Vec (Std.Usize × Std.Usize)) (gamma : Slice field.Fp)
  (p : Slice field.Fp) (f : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, f1) => lppc.System.parallel_sum_loop.body i i1 v v1 v2 gamma p
      iter1 f1)
    (iter, f)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::parallel_sum]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.parallel_sum
  (self : lppc.System) (gamma : Slice field.Fp) (p : Slice field.Fp) :
  Result field.Fp
  := do
  let i := alloc.vec.Vec.len self.parallel
  lppc.System.parallel_sum_loop { start := 0#usize, «end» := i } self.s
    self.rows self.parallel self.global self.pairs gamma p field.Fp.ZERO

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::global_sum]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.global_sum_loop0.body
  (i : Std.Usize) (lin : Slice (alloc.vec.Vec field.Fp)) (lw : Slice field.Fp)
  (p : Slice field.Fp) (iter : core.ops.range.Range Std.Usize) (gl : field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gl)
  | some r =>
    let v ← Slice.index_usize lin r
    let s := alloc.vec.Vec.deref v
    let f ← poly.dot s lw i
    let f1 ← Slice.index_usize p r
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let gl1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign gl f2
    ok (cont (iter1, gl1))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::global_sum]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.global_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (lin : Slice (alloc.vec.Vec field.Fp)) (lw : Slice field.Fp)
  (p : Slice field.Fp) (gl : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, gl1) => lppc.System.global_sum_loop0.body i lin lw p iter1
      gl1)
    (iter, gl)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::global_sum]: loop body 1:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.System.global_sum_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (quad : Slice (alloc.vec.Vec field.Fp)) (lw : Slice field.Fp)
  (p : Slice field.Fp) (iter : core.ops.range.Range Std.Usize) (gl : field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gl)
  | some i1 =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i1
    let v1 ← Slice.index_usize quad i1
    let s := alloc.vec.Vec.deref v1
    let f ← poly.dot s lw i
    let f1 ← Slice.index_usize p a
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← Slice.index_usize p b
    let f4 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f3
    let gl1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign gl f4
    ok (cont (iter1, gl1))

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::global_sum]: loop 1:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.System.global_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (quad : Slice (alloc.vec.Vec field.Fp)) (lw : Slice field.Fp)
  (p : Slice field.Fp) (gl : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, gl1) => lppc.System.global_sum_loop1.body i v quad lw p iter1
      gl1)
    (iter, gl)

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::global_sum]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.global_sum
  (self : lppc.System) (lin : Slice (alloc.vec.Vec field.Fp))
  (quad : Slice (alloc.vec.Vec field.Fp)) (lw : Slice field.Fp)
  (p : Slice field.Fp) :
  Result field.Fp
  := do
  let gl ←
    lppc.System.global_sum_loop0 { start := 0#usize, «end» := self.rows }
      self.s lin lw p field.Fp.ZERO
  let i := alloc.vec.Vec.len self.pairs
  lppc.System.global_sum_loop1 { start := 0#usize, «end» := i } self.s
    self.pairs quad lw p gl

/-- [glaze_proof::lppc::{glaze_proof::lppc::System}::challenges]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.System.challenges (self : lppc.System) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.parallel
  let i1 := alloc.vec.Vec.len self.global
  i + i1

/-- [glaze_proof::lppc::{glaze_proof::lppc::Frame}::new]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.Frame.new (s : Std.Usize) (lp : Std.Usize) : Result lppc.Frame := do
  let i ← s + lp
  let v ← poly.small_points 0#u64 i
  let rows ← poly.Interp.new v
  let v1 ← poly.small_points 0#u64 s
  let omega ← poly.Interp.new v1
  let s1 := alloc.vec.Vec.deref omega.points
  let vanish ← poly.from_roots s1
  let i1 ← s + lp
  let dw ← i1 - 1#usize
  let i2 ← lppc.DEGREE * dw
  let i3 ← i2 - s
  let i4 ← 3#usize * s
  let i5 ← 2#usize * lp
  let i6 ← i4 + i5
  let i7 ← i6 - 3#usize
  ok { s, lp, rows, omega, vanish, dw, d1 := i3, dgl := i7 }

/-- [glaze_proof::lppc::constant]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.constant_loop.body
  (i : poly.Interp) (q2 : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some h =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        i.points h
    let f ← poly.eval q2 w
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f w
    let sum1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign sum f1
    ok (cont (iter1, sum1))

/-- [glaze_proof::lppc::constant]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.constant_loop
  (iter : core.ops.range.Range Std.Usize) (i : poly.Interp)
  (q2 : Slice field.Fp) (sum : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, sum1) => lppc.constant_loop.body i q2 iter1 sum1)
    (iter, sum)

/-- [glaze_proof::lppc::constant]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.constant
  (fr : lppc.Frame) (target : field.Fp) (q2 : Slice field.Fp) :
  Result field.Fp
  := do
  let sum ←
    lppc.constant_loop { start := 0#usize, «end» := fr.s } fr.omega q2
      field.Fp.ZERO
  let f ← field.Fp.Insts.CoreOpsArithSubFpFp.sub target sum
  let i ← lift (UScalar.cast .U64 fr.s)
  let f1 ← field.Fp.new i
  let f2 ← field.Fp.inverse f1
  field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2

/-- [glaze_proof::lppc::repetition]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.repetition_loop.body
  (sys : lppc.System) (fr : lppc.Frame) (g : Slice field.Fp)
  (q1 : Slice field.Fp) (q2 : Slice field.Fp) («at» : Slice lppc.AtPoint)
  (k : Std.Usize) (c : field.Fp) (lin : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (quad : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let ap ← Slice.index_usize «at» i
    let ap1 ← Slice.index_usize «at» i
    let s := alloc.vec.Vec.deref ap1.rows
    let f ← lppc.System.parallel_sum sys g s
    let s1 := alloc.vec.Vec.deref fr.vanish
    let f1 ← poly.eval s1 ap.e
    let f2 ← poly.eval q1 ap.e
    let ap2 ← Slice.index_usize «at» i
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        ap2.m1 k
    let f4 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let f5 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f4
    let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f5 f
    let s2 := alloc.vec.Vec.deref lin
    let s3 := alloc.vec.Vec.deref quad
    let v ← poly.Interp.weights fr.omega ap.e
    let s4 := alloc.vec.Vec.deref v
    let ap3 ← Slice.index_usize «at» i
    let s5 := alloc.vec.Vec.deref ap3.rows
    let gl ← lppc.System.global_sum sys s2 s3 s4 s5
    let f6 ← poly.eval q2 ap.e
    let f7 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 ap.e
    let f8 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f7 c
    let ap4 ← Slice.index_usize «at» i
    let f9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        ap4.m2 k
    let f10 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f9 gl
    let b1 ← field.Fp.Insts.CoreCmpPartialEqFp.eq f8 f10
    ok (cont (iter1, (ok1 && b) && b1))

/-- [glaze_proof::lppc::repetition]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.repetition_loop
  (iter : core.ops.range.Range Std.Usize) (sys : lppc.System) (fr : lppc.Frame)
  (g : Slice field.Fp) (q1 : Slice field.Fp) (q2 : Slice field.Fp)
  («at» : Slice lppc.AtPoint) (k : Std.Usize) (c : field.Fp)
  (lin : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (quad : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => lppc.repetition_loop.body sys fr g q1 q2 «at» k c lin
      quad iter1 ok2)
    (iter, ok1)

/-- [glaze_proof::lppc::repetition]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.repetition
  (sys : lppc.System) (fr : lppc.Frame) (g : Slice field.Fp)
  (q1 : Slice field.Fp) (q2 : Slice field.Fp) («at» : Slice lppc.AtPoint)
  (k : Std.Usize) :
  Result Bool
  := do
  let f ← lppc.System.target sys g
  let c ← lppc.constant fr f q2
  let (lin, quad) ← lppc.System.weights sys g
  let i := Slice.len «at»
  lppc.repetition_loop { start := 0#usize, «end» := i } sys fr g q1 q2 «at» k c
    lin quad true

/-- [glaze_proof::lppc::check]: loop body 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.lppc.check_loop.body
  (sys : lppc.System) (fr : lppc.Frame)
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (q1 : Slice (alloc.vec.Vec field.Fp)) (q2 : Slice (alloc.vec.Vec field.Fp))
  («at» : Slice lppc.AtPoint) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let v ← Slice.index_usize gamma k
    let s := alloc.vec.Vec.deref v
    let v1 ← Slice.index_usize q1 k
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← Slice.index_usize q2 k
    let s2 := alloc.vec.Vec.deref v2
    let b ← lppc.repetition sys fr s s1 s2 «at» k
    ok (cont (iter1, ok1 && b))

/-- [glaze_proof::lppc::check]: loop 0:
    Source: 'glaze/proof/src/lppc.rs' -/
@[rust_loop]
def _root_.glaze_proof.lppc.check_loop
  (iter : core.ops.range.Range Std.Usize) (sys : lppc.System) (fr : lppc.Frame)
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (q1 : Slice (alloc.vec.Vec field.Fp)) (q2 : Slice (alloc.vec.Vec field.Fp))
  («at» : Slice lppc.AtPoint) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => lppc.check_loop.body sys fr gamma q1 q2 «at» iter1
      ok2)
    (iter, ok1)

/-- [glaze_proof::lppc::check]:
    Source: 'glaze/proof/src/lppc.rs' -/
def _root_.glaze_proof.lppc.check
  (sys : lppc.System) (fr : lppc.Frame)
  (gamma : Slice (alloc.vec.Vec field.Fp))
  (q1 : Slice (alloc.vec.Vec field.Fp)) (q2 : Slice (alloc.vec.Vec field.Fp))
  («at» : Slice lppc.AtPoint) :
  Result Bool
  := do
  let i := Slice.len gamma
  lppc.check_loop { start := 0#usize, «end» := i } sys fr gamma q1 q2 «at» true

end glaze_proof
