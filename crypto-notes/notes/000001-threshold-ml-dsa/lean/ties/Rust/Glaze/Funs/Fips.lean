-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::fips::challenge]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.challenge_loop.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← mldsa.ring.centre i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [glaze::fips::challenge]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.challenge_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => fips.challenge_loop.body c iter1 out1)
    (iter, out)

/-- [glaze::fips::challenge]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.challenge
  (format : params.Format) (mu : Array Std.U8 64#usize)
  (w1 : Slice (Array Std.U32 256#usize)) :
  Result ((Array Std.U8 64#usize) × (Array Std.I64 256#usize))
  := do
  let s ← params.Format.set format
  let c_tilde ← mldsa.hash.commitment_hash s mu w1
  let s1 ← params.Format.set format
  let s2 ← lift (Array.to_slice c_tilde)
  let c ← mldsa.sample.challenge s1 s2
  let out := Array.repeat 256#usize 0#i64
  let out1 ← fips.challenge_loop { start := 0#usize, «end» := 256#usize } c out
  ok (c_tilde, out1)

/-- [glaze::fips::GAMMA1]
    Source: 'glaze/core/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.glaze.fips.GAMMA1 : Result Std.I64 := 1#i64 <<< 19#i32

/-- [glaze::fips::reduce]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.reduce_loop.body
  (x : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← mldsa.ring.reduce_signed i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [glaze::fips::reduce]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => fips.reduce_loop.body x iter1 out1)
    (iter, out)

/-- [glaze::fips::reduce]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.reduce
  (x : Array Std.I64 256#usize) : Result (Array Std.U32 256#usize) := do
  let out := Array.repeat 256#usize 0#u32
  fips.reduce_loop { start := 0#usize, «end» := 256#usize } x out

/-- [glaze::fips::short]: loop body 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.short_loop0_loop0.body
  (z : Slice (Array Std.I64 256#usize)) (bound : Std.I64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let i1 ← -. bound
    let a ← Slice.index_usize z i
    let i2 ← Array.index_usize a j
    let b : Bool ←
      if i1 < i2
      then
        do
        let a1 ← Slice.index_usize z i
        let i3 ← Array.index_usize a1 j
        ok (i3 < bound)
      else ok false
    ok (cont (iter1, ok1 && b))

/-- [glaze::fips::short]: loop 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.short_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.I64 256#usize))
  (bound : Std.I64) (ok1 : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => fips.short_loop0_loop0.body z bound i iter1 ok2)
    (iter, ok1)

/-- [glaze::fips::short]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.short_loop0.body
  (z : Slice (Array Std.I64 256#usize)) (bound : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let ok2 ←
      fips.short_loop0_loop0 { start := 0#usize, «end» := 256#usize } z bound
        ok1 i
    ok (cont (iter1, ok2))

/-- [glaze::fips::short]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.short_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.I64 256#usize))
  (bound : Std.I64) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => fips.short_loop0.body z bound iter1 ok2)
    (iter, ok1)

/-- [glaze::fips::short]:
    Source: 'glaze/core/src/fips.rs' -/
@[reducible]
def _root_.glaze.fips.short
  (z : Slice (Array Std.I64 256#usize)) (l : Std.Usize) (bound : Std.I64) :
  Result Bool
  := do
  fips.short_loop0 { start := 0#usize, «end» := l } z bound true

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.of_key_loop0.body
  (s : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (s1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some i =>
    let a ← Slice.index_usize s i
    let a1 ← fips.reduce a
    let s11 ← alloc.vec.Vec.push s1 a1
    ok (cont (iter1, s11))

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.of_key_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice (Array Std.I64 256#usize))
  (s1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, s11) => fips.Public.of_key_loop0.body s iter1 s11)
    (iter, s1)

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop body 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.of_key_loop1.body
  (s : Slice (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let i ← l + r
    let a ← Slice.index_usize s i
    let s2 ← fips.reduce a
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t r
    let a2 ← mldsa.ring.add_assign a1 s2
    let t1 := index_mut_back a2
    ok (cont (iter1, t1))

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.of_key_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Slice (Array Std.I64 256#usize))
  (l : Std.Usize) (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => fips.Public.of_key_loop1.body s l iter1 t1)
    (iter, t)

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop body 3:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.of_key_loop2_loop0.body
  (lo : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize lo i
    let i2 ← lift (IScalar.cast .I64 i1)
    let a ← Array.update x i i2
    ok (cont (iter1, a))

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop 3:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.of_key_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (lo : Array Std.I32 256#usize)
  (x : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, x1) => fips.Public.of_key_loop2_loop0.body lo iter1 x1)
    (iter, x)

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop body 2:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.of_key_loop2.body
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some r =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) t r
    let (hi, lo) ← mldsa.round.power2rounds a
    let t11 ← alloc.vec.Vec.push t1 hi
    let x := Array.repeat 256#usize 0#i64
    let x1 ←
      fips.Public.of_key_loop2_loop0 { start := 0#usize, «end» := 256#usize }
        lo x
    let t01 ← alloc.vec.Vec.push t0 x1
    ok (cont (iter1, t11, t01))

/-- [glaze::fips::{glaze::fips::Public}::of_key]: loop 2:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.of_key_loop2
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => fips.Public.of_key_loop2.body t iter1 t11 t01)
    (iter, t1, t0)

/-- [glaze::fips::{glaze::fips::Public}::of_key]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.Public.of_key
  (format : params.Format) (rho : Array Std.U8 32#usize)
  (s : Slice (Array Std.I64 256#usize)) :
  Result fips.Public
  := do
  let k ← params.Format.k format
  let l ← params.Format.l format
  let s1 ← params.Format.set format
  let a ← mldsa.sample.expand_a s1 rho
  let s11 := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) l
  let s12 ← fips.Public.of_key_loop0 { start := 0#usize, «end» := l } s s11
  let a1 := Array.repeat 256#usize 0#u32
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 k
  let s2 := alloc.vec.Vec.deref s12
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
  let s4 ← mldsa.ring.Matrix.times a s2 s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) s12
  let t1 := deref_mut_back s4
  let t2 ← fips.Public.of_key_loop1 { start := 0#usize, «end» := k } s l t1
  let s5 := alloc.vec.Vec.deref t2
  ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize core.marker.CopyU32) s5
  let t11 := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) k
  let t0 := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) k
  let (t12, t01) ←
    fips.Public.of_key_loop2 { start := 0#usize, «end» := k } t2 t11 t0
  let s6 ← params.Format.set format
  let i ← mldsa.params.Set.pk_len s6
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let s7 ← params.Format.set format
  let s8 := alloc.vec.Vec.deref t12
  let (s9, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pk)
  let s10 ← mldsa.encode.pk_encode s7 rho s8 s9
  let pk1 := deref_mut_back1 s10
  let s13 := alloc.vec.Vec.deref pk1
  let tr ← mldsa.hash.tr s13
  ok { format, rho, a, t1 := t12, t0 := t01, pk := pk1, tr }

/-- [glaze::fips::{glaze::fips::Public}::from_parts]: loop body 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.from_parts_loop0_loop0.body
  (t1 : Slice (Array Std.I64 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let a ← Slice.index_usize t1 r
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U32 i1)
    let a1 ← Array.update p i i2
    ok (cont (iter1, a1))

/-- [glaze::fips::{glaze::fips::Public}::from_parts]: loop 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.from_parts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t1 : Slice (Array Std.I64 256#usize)) (r : Std.Usize)
  (p : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, p1) => fips.Public.from_parts_loop0_loop0.body t1 r iter1 p1)
    (iter, p)

/-- [glaze::fips::{glaze::fips::Public}::from_parts]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.from_parts_loop0.body
  (t1 : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some r =>
    let p := Array.repeat 256#usize 0#u32
    let p1 ←
      fips.Public.from_parts_loop0_loop0
        { start := 0#usize, «end» := 256#usize } t1 r p
    let high1 ← alloc.vec.Vec.push high p1
    ok (cont (iter1, high1))

/-- [glaze::fips::{glaze::fips::Public}::from_parts]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.from_parts_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t1 : Slice (Array Std.I64 256#usize))
  (high : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, high1) => fips.Public.from_parts_loop0.body t1 iter1 high1)
    (iter, high)

/-- [glaze::fips::{glaze::fips::Public}::from_parts]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.Public.from_parts
  (format : params.Format) (rho : Array Std.U8 32#usize)
  (t1 : Slice (Array Std.I64 256#usize)) (t0 : Slice (Array Std.I64 256#usize))
  :
  Result fips.Public
  := do
  let k ← params.Format.k format
  let s ← params.Format.set format
  let a ← mldsa.sample.expand_a s rho
  let high := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) k
  let high1 ←
    fips.Public.from_parts_loop0 { start := 0#usize, «end» := k } t1 high
  let s1 ← params.Format.set format
  let i ← mldsa.params.Set.pk_len s1
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let s2 ← params.Format.set format
  let s3 := alloc.vec.Vec.deref high1
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let s5 ← mldsa.encode.pk_encode s2 rho s3 s4
  let pk1 := deref_mut_back s5
  let s6 := alloc.vec.Vec.deref pk1
  let tr ← mldsa.hash.tr s6
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI64) t0
  ok { format, rho, a, t1 := high1, t0 := v, pk := pk1, tr }

/-- [glaze::fips::{glaze::fips::Public}::image]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.image_loop0.body
  (y : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (y1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y1)
  | some i =>
    let a ← Slice.index_usize y i
    let a1 ← fips.reduce a
    let y11 ← alloc.vec.Vec.push y1 a1
    ok (cont (iter1, y11))

/-- [glaze::fips::{glaze::fips::Public}::image]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.image_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I64 256#usize))
  (y1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, y11) => fips.Public.image_loop0.body y iter1 y11)
    (iter, y1)

/-- [glaze::fips::{glaze::fips::Public}::image]: loop body 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.image_loop1.body
  (y : Slice (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some r =>
    let i ← l + r
    let a ← Slice.index_usize y i
    let y2 ← fips.reduce a
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w r
    let a2 ← mldsa.ring.add_assign a1 y2
    let w1 := index_mut_back a2
    ok (cont (iter1, w1))

/-- [glaze::fips::{glaze::fips::Public}::image]: loop 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.image_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I64 256#usize))
  (l : Std.Usize) (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => fips.Public.image_loop1.body y l iter1 w1)
    (iter, w)

/-- [glaze::fips::{glaze::fips::Public}::image]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.Public.image
  (self : fips.Public) (y : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let k ← params.Format.k self.format
  let l ← params.Format.l self.format
  let y1 := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) l
  let y11 ← fips.Public.image_loop0 { start := 0#usize, «end» := l } y y1
  let a := Array.repeat 256#usize 0#u32
  let w ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      k
  let s := alloc.vec.Vec.deref y11
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
  let s2 ← mldsa.ring.Matrix.times self.a s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) y11
  let w1 := deref_mut_back s2
  fips.Public.image_loop1 { start := 0#usize, «end» := k } y l w1

/-- [glaze::fips::{glaze::fips::Public}::finish]: loop body 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.finish_loop0.body
  (z : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (zq : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zq)
  | some i =>
    let a ← Slice.index_usize z i
    let a1 ← fips.reduce a
    let zq1 ← alloc.vec.Vec.push zq a1
    ok (cont (iter1, zq1))

/-- [glaze::fips::{glaze::fips::Public}::finish]: loop 0:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.I64 256#usize))
  (zq : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, zq1) => fips.Public.finish_loop0.body z iter1 zq1)
    (iter, zq)

/-- [glaze::fips::{glaze::fips::Public}::finish]: loop body 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.glaze.fips.Public.finish_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (w1 : Slice (Array Std.U32 256#usize)) (set : mldsa.params.Set)
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (h : alloc.vec.Vec (Array Bool 256#usize)) (ones : Std.Usize) (gives : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Bool 256#usize)) × Std.Usize ×
    Bool) ((alloc.vec.Vec (Array Bool 256#usize)) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, ones, gives))
  | some r =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v r
    let ct1 ← mldsa.ring.multiply c a
    let i ← 1#u32 <<< 13#i32
    let ct11 ← mldsa.ring.scale ct1 i
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v1 r
    let a2 ← mldsa.ring.sub_assign a1 ct11
    let v2 := index_mut_back a2
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v2 r
    let a4 ← mldsa.round.high_bits set a3
    let a5 ← Slice.index_usize w1 r
    let row ← mldsa.round.differences a4 a5
    let a6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v2 r
    let a7 ← mldsa.round.use_hints set row a6
    let a8 ← Slice.index_usize w1 r
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a7 a8
    let i1 ← mldsa.round.weight row
    let i2 ← lift (UScalar.cast .Usize i1)
    let ones1 ← ones + i2
    let h1 ← alloc.vec.Vec.push h row
    ok (cont (iter1, v2, h1, ones1, gives && b))

/-- [glaze::fips::{glaze::fips::Public}::finish]: loop 1:
    Source: 'glaze/core/src/fips.rs' -/
@[rust_loop]
def _root_.glaze.fips.Public.finish_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (w1 : Slice (Array Std.U32 256#usize)) (set : mldsa.params.Set)
  (c : Array Std.U32 256#usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (h : alloc.vec.Vec (Array Bool 256#usize)) (ones : Std.Usize) (gives : Bool)
  :
  Result ((alloc.vec.Vec (Array Bool 256#usize)) × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, v2, h1, ones1, gives1) => fips.Public.finish_loop1.body v w1
      set c iter1 v2 h1 ones1 gives1)
    (iter, v1, h, ones, gives)

/-- [glaze::fips::{glaze::fips::Public}::finish]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.Public.finish
  (self : fips.Public) (c_tilde : Slice Std.U8)
  (z : Slice (Array Std.I64 256#usize)) (w1 : Slice (Array Std.U32 256#usize))
  :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let set ← params.Format.set self.format
  let k ← params.Format.k self.format
  let l ← params.Format.l self.format
  let i ← params.Format.beta self.format
  let i1 ← fips.GAMMA1
  let i2 ← i1 - i
  let b ← fips.short z l i2
  if b
  then
    let c ← mldsa.sample.challenge set c_tilde
    let zq := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) l
    let zq1 ← fips.Public.finish_loop0 { start := 0#usize, «end» := l } z zq
    let a := Array.repeat 256#usize 0#u32
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
        a k
    let s := alloc.vec.Vec.deref zq1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← mldsa.ring.Matrix.times self.a s s1
    let h := alloc.vec.Vec.with_capacity (Array Bool 256#usize) k
    let v1 := deref_mut_back s2
    let (h1, ones, gives) ←
      fips.Public.finish_loop1 { start := 0#usize, «end» := k } self.t1 w1 set
        c v1 h 0#usize true
    if gives
    then
      let i3 ← params.Format.omega self.format
      if ones > i3
      then ok none
      else
        let i4 ← mldsa.params.Set.sig_len set
        let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
        let s3 := alloc.vec.Vec.deref zq1
        let s4 := alloc.vec.Vec.deref h1
        let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sig)
        let (b1, s6) ← mldsa.encode.sig_encode set c_tilde s3 s4 s5
        if b1
        then let sig1 := deref_mut_back1 s6
             ok (some sig1)
        else ok none
    else ok none
  else ok none

/-- [glaze::fips::mu]:
    Source: 'glaze/core/src/fips.rs' -/
def _root_.glaze.fips.mu
  (p : fips.Public) (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← mldsa.keccak.Xof.shake256
  let s ← lift (Array.to_slice p.tr)
  let x1 ← mldsa.keccak.Xof.with x s
  let a := Array.repeat 2#usize 0#u8
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let x3 ← mldsa.keccak.Xof.with x2 message
  mldsa.keccak.Xof.digest64 x3

end glaze
