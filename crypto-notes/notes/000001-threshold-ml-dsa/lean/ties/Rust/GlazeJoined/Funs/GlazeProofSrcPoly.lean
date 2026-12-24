-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::coeffs]: loop body 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.Interp.coeffs_loop0_loop0.body
  (v : glaze_proof.field.Fp) (b : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (c : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) c k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) b k
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul v f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let c1 := index_mut_back f3
    ok (cont (iter1, c1))

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::coeffs]: loop 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.Interp.coeffs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (c : alloc.vec.Vec glaze_proof.field.Fp) (v : glaze_proof.field.Fp)
  (b : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, c1) => glaze_proof.poly.Interp.coeffs_loop0_loop0.body v b
      iter1 c1)
    (iter, c)

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::coeffs]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.Interp.coeffs_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (values : Slice glaze_proof.field.Fp) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (c : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let v1 ← Slice.index_usize values i
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v i
    let c1 ←
      glaze_proof.poly.Interp.coeffs_loop0_loop0
        { start := 0#usize, «end» := n } c v1 b
    ok (cont (iter1, c1))

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::coeffs]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.Interp.coeffs_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (values : Slice glaze_proof.field.Fp) (n : Std.Usize)
  (c : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, c1) => glaze_proof.poly.Interp.coeffs_loop0.body v values n
      iter1 c1)
    (iter, c)

/-- [glaze_proof::poly::{glaze_proof::poly::Interp}::coeffs]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_joined.glaze_proof.poly.Interp.coeffs
  (self : glaze_proof.poly.Interp) (values : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let n := alloc.vec.Vec.len self.points
  let c ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO n
  let i := Slice.len values
  glaze_proof.poly.Interp.coeffs_loop0 { start := 0#usize, «end» := i }
    self.basis values n c

/-- [glaze_proof::poly::butterflies]: loop body 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.butterflies_loop0_loop0.body
  (twiddles : Slice glaze_proof.field.Fp) (half : Std.Usize)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some k =>
    let i ← start + k
    let u ← Slice.index_usize a i
    let i1 ← start + k
    let i2 ← i1 + half
    let f ← Slice.index_usize a i2
    let f1 ← Slice.index_usize twiddles k
    let v ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add u v
    let i3 ← start + k
    let a1 ← Slice.update a i3 f2
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub u v
    let i4 ← start + k
    let i5 ← i4 + half
    let s ← Slice.update a1 i5 f3
    ok (cont (iter1, s))

/-- [glaze_proof::poly::butterflies]: loop 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.butterflies_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice glaze_proof.field.Fp)
  (twiddles : Slice glaze_proof.field.Fp) (half : Std.Usize)
  (start : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, a1) => glaze_proof.poly.butterflies_loop0_loop0.body twiddles
      half start iter1 a1)
    (iter, a)

/-- [glaze_proof::poly::butterflies]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.butterflies_loop0.body
  (twiddles : Slice glaze_proof.field.Fp) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some block =>
    let i ← 2#usize * half
    let start ← i * block
    let a1 ←
      glaze_proof.poly.butterflies_loop0_loop0
        { start := 0#usize, «end» := half } a twiddles half start
    ok (cont (iter1, a1))

/-- [glaze_proof::poly::butterflies]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.butterflies_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice glaze_proof.field.Fp)
  (twiddles : Slice glaze_proof.field.Fp) (half : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, a1) => glaze_proof.poly.butterflies_loop0.body twiddles half
      iter1 a1)
    (iter, a)

/-- [glaze_proof::poly::butterflies]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_joined.glaze_proof.poly.butterflies
  (a : Slice glaze_proof.field.Fp) (twiddles : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let half := Slice.len twiddles
  let i := Slice.len a
  let i1 ← 2#usize * half
  let i2 ← i / i1
  glaze_proof.poly.butterflies_loop0 { start := 0#usize, «end» := i2 } a
    twiddles half

/-- [glaze_proof::poly::set_powers]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.set_powers_loop.body
  (step : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) (t : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze_proof.field.Fp) (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out t
    let t1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign t step
    ok (cont (iter1, out1, t1))

/-- [glaze_proof::poly::set_powers]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.set_powers_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) (step : glaze_proof.field.Fp)
  (t : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1, t1) => glaze_proof.poly.set_powers_loop.body step iter1
      out1 t1)
    (iter, out, t)

/-- [glaze_proof::poly::set_powers]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_joined.glaze_proof.poly.set_powers
  (out : alloc.vec.Vec glaze_proof.field.Fp) (step : glaze_proof.field.Fp)
  (count : Std.Usize) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let out1 ← alloc.vec.Vec.clear Global out
  glaze_proof.poly.set_powers_loop { start := 0#usize, «end» := count } out1
    step glaze_proof.field.Fp.ONE

/-- [glaze_proof::poly::next_reversed]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.next_reversed_loop.body
  (j : Std.Usize) (bit : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
  := do
  let i ← lift (j &&& bit)
  if i != 0#usize
  then let j1 ← lift (j ^^^ bit)
       let bit1 ← bit >>> 1#i32
       ok (cont (j1, bit1))
  else ok (done (j, bit))

/-- [glaze_proof::poly::next_reversed]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.next_reversed_loop
  (j : Std.Usize) (bit : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  loop
    (fun (j1, bit1) => glaze_proof.poly.next_reversed_loop.body j1 bit1)
    (j, bit)

/-- [glaze_proof::poly::next_reversed]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_joined.glaze_proof.poly.next_reversed
  (j : Std.Usize) (n : Std.Usize) : Result Std.Usize := do
  let bit ← n >>> 1#i32
  let (j1, bit1) ← glaze_proof.poly.next_reversed_loop j bit
  ok (j1 ||| bit1)

/-- [glaze_proof::poly::ntt]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.ntt_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice glaze_proof.field.Fp) (j : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × Std.Usize) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let j1 ← glaze_proof.poly.next_reversed j n
    if i < j1
    then let a1 ← core.slice.Slice.swap a i j1
         ok (cont (iter1, a1, j1))
    else ok (cont (iter1, a, j1))

/-- [glaze_proof::poly::ntt]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.ntt_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice glaze_proof.field.Fp)
  (n : Std.Usize) (j : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, a1, j1) => glaze_proof.poly.ntt_loop0.body n iter1 a1 j1)
    (iter, a, j)

/-- [glaze_proof::poly::ntt]: loop body 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.ntt_loop1.body
  (w : glaze_proof.field.Fp) (n : Std.Usize) (a : Slice glaze_proof.field.Fp)
  (len : Std.Usize) (twiddles : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((Slice glaze_proof.field.Fp) × Std.Usize ×
    (alloc.vec.Vec glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  if len <= n
  then
    let i ← n / len
    let i1 ← lift (UScalar.cast .U64 i)
    let f ← glaze_proof.field.Fp.pow w i1
    let i2 ← len / 2#usize
    let twiddles1 ← glaze_proof.poly.set_powers twiddles f i2
    let s := alloc.vec.Vec.deref twiddles1
    let a1 ← glaze_proof.poly.butterflies a s
    let len1 ← len <<< 1#i32
    ok (cont (a1, len1, twiddles1))
  else ok (done a)

/-- [glaze_proof::poly::ntt]: loop 1:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.ntt_loop1
  (a : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp) (n : Std.Usize)
  (len : Std.Usize) (twiddles : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (a1, len1, twiddles1) => glaze_proof.poly.ntt_loop1.body w n a1 len1
      twiddles1)
    (a, len, twiddles)

/-- [glaze_proof::poly::ntt]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_joined.glaze_proof.poly.ntt
  (a : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let n := Slice.len a
  let i ← lift (core.num.Usize.wrapping_sub n 1#usize)
  let i1 ← lift (n &&& i)
  massert (i1 = 0#usize)
  let a1 ←
    glaze_proof.poly.ntt_loop0 { start := 1#usize, «end» := n } a n 0#usize
  let i2 ← n / 2#usize
  let twiddles := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i2
  glaze_proof.poly.ntt_loop1 a1 w n 2#usize twiddles

/-- [glaze_proof::poly::intt]: loop body 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.poly.intt_loop.body
  (scale : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (a : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let (f, index_mut_back) ← Slice.index_mut_usize a i
    let f1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign f scale
    let s := index_mut_back f1
    ok (cont (iter1, s))

/-- [glaze_proof::poly::intt]: loop 0:
    Source: 'glaze/proof/src/poly.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.poly.intt_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice glaze_proof.field.Fp)
  (scale : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, a1) => glaze_proof.poly.intt_loop.body scale iter1 a1)
    (iter, a)

/-- [glaze_proof::poly::intt]:
    Source: 'glaze/proof/src/poly.rs' -/
def _root_.glaze_joined.glaze_proof.poly.intt
  (a : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let f ← glaze_proof.field.Fp.inverse w
  let a1 ← glaze_proof.poly.ntt a f
  let i := Slice.len a1
  let i1 ← lift (UScalar.cast .U64 i)
  let f1 ← glaze_proof.field.Fp.new i1
  let scale ← glaze_proof.field.Fp.inverse f1
  let i2 := Slice.len a1
  glaze_proof.poly.intt_loop { start := 0#usize, «end» := i2 } a1 scale

end glaze_joined
