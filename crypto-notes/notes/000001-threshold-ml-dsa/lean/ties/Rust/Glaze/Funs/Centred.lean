-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Fips
import Rust.Glaze.Funs.List
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Quick
import Rust.Glaze.Funs.Ring
import Rust.Glaze.Funs.Steer
import Rust.Std.Extra.Euclid
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::centred::TRIALS]
    Source: 'glaze/core/src/centred.rs' -/
@[global_simps, irreducible] def _root_.glaze.centred.TRIALS : Std.Usize := 4096#usize

/-- [glaze::centred::digest]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.digest
  (rho : Array Std.U8 32#usize) (file : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice rho)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, file ]))
  let x ← draw.labelled (Rust.toStr "glaze/basis") s1
  mldsa.keccak.Xof.digest64 x

/-- [glaze::centred::noise]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.noise_loop.body
  (dev : Std.I64) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw × (Array
    Std.I64 256#usize)) ((Array Std.I64 256#usize) × draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, d))
  | some i =>
    let ((a, b), d1) ← quick.pair d
    let i1 ← lift (IScalar.cast .I128 dev)
    let i2 ← quick.mul i1 a
    let i3 ← 2#usize * i
    let i4 ← lift (IScalar.cast .I64 i2)
    let out1 ← Array.update out i3 i4
    let i5 ← lift (IScalar.cast .I128 dev)
    let i6 ← quick.mul i5 b
    let i7 ← 2#usize * i
    let i8 ← i7 + 1#usize
    let i9 ← lift (IScalar.cast .I64 i6)
    let a1 ← Array.update out1 i8 i9
    ok (cont (iter1, d1, a1))

/-- [glaze::centred::noise]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.noise_loop
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw) (dev : Std.I64)
  (out : Array Std.I64 256#usize) :
  Result ((Array Std.I64 256#usize) × draw.Draw)
  := do
  loop
    (fun (iter1, d1, out1) => centred.noise_loop.body dev iter1 d1 out1)
    (iter, d, out)

/-- [glaze::centred::noise]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.noise
  (d : draw.Draw) (dev : Std.I64) :
  Result ((Array Std.I64 256#usize) × draw.Draw)
  := do
  let out := Array.repeat 256#usize 0#i64
  centred.noise_loop { start := 0#usize, «end» := 128#usize } d dev out

/-- [glaze::centred::two_bytes]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.two_bytes_loop.body
  (mask : Std.U16) (b : Array Std.U8 512#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize)) (Array Std.U16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize b i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize b i4
    let i6 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i5 ]))
    let i7 ← lift (i6 &&& mask)
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [glaze::centred::two_bytes]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.two_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Std.U16)
  (b : Array Std.U8 512#usize) (out : Array Std.U16 256#usize) :
  Result (Array Std.U16 256#usize)
  := do
  loop
    (fun (iter1, out1) => centred.two_bytes_loop.body mask b iter1 out1)
    (iter, out)

/-- [glaze::centred::two_bytes]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.two_bytes
  (d : draw.Draw) (mask : Std.U16) :
  Result ((Array Std.U16 256#usize) × draw.Draw)
  := do
  let b := Array.repeat 512#usize 0#u8
  let out := Array.repeat 256#usize 0#u16
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (d1, s1) ← draw.Draw.fill d s
  let b1 := to_slice_mut_back s1
  let out1 ←
    centred.two_bytes_loop { start := 0#usize, «end» := 256#usize } mask b1 out
  ok (out1, d1)

/-- [glaze::centred::trial]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop0.body
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (x : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (Array Std.U16 256#usize))) (draw.Draw × (alloc.vec.Vec
    (Array Std.U16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, x))
  | some _ =>
    let i1 ← 1#u16 <<< i
    let i2 ← i1 - 1#u16
    let (a, d1) ← centred.two_bytes d i2
    let x1 ← alloc.vec.Vec.push x a
    ok (cont (iter1, d1, x1))

/-- [glaze::centred::trial]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (d : draw.Draw)
  (x : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (draw.Draw × (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, d1, x1) => centred.trial_loop0.body i iter1 d1 x1)
    (iter, d, x)

/-- [glaze::centred::trial]: loop body 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop1_loop0.body
  (i : Std.Usize) (low : Array Std.U16 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some j =>
    let i1 ← Array.index_usize low j
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_sub i2 4095#i64)
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t0 i
    let a1 ← Array.update a j i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze::centred::trial]: loop 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.Usize)
  (low : Array Std.U16 256#usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, t01) => centred.trial_loop1_loop0.body i low iter1 t01)
    (iter, t0)

/-- [glaze::centred::trial]: loop body 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop1.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))) (draw.Draw × (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, t0))
  | some i =>
    let (low, d1) ← centred.two_bytes d 8191#u16
    let t01 ←
      centred.trial_loop1_loop0 { start := 0#usize, «end» := 256#usize } t0 i
        low
    ok (cont (iter1, d1, t01))

/-- [glaze::centred::trial]: loop 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop1
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, d1, t01) => centred.trial_loop1.body iter1 d1 t01)
    (iter, d, t0)

/-- [glaze::centred::trial]: loop body 3:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop2.body
  (f : params.Format) (y : Array Std.I64 256#usize)
  (u : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (pass : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some i =>
    let i1 ← Array.index_usize y i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) u 0#usize
    let i2 ← Array.index_usize a i
    let i3 ← i1 + i2
    let i4 ← core.num.I64.abs i3
    let i5 ← params.Format.beta f
    let i6 ← fips.GAMMA1
    let i7 ← i6 - i5
    ok (cont (iter1, pass && (i4 < i7)))

/-- [glaze::centred::trial]: loop 3:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop2
  (iter : core.ops.range.Range Std.Usize) (f : params.Format)
  (y : Array Std.I64 256#usize) (u : alloc.vec.Vec (Array Std.I64 256#usize))
  (pass : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, pass1) => centred.trial_loop2.body f y u iter1 pass1)
    (iter, pass)

/-- [glaze::centred::trial]: loop body 5:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop3_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v i
    let i1 ← Array.index_usize a j
    let i2 ← Array.index_usize e j
    let i3 ← i1 - i2
    let i4 ← Array.index_usize ct0 j
    let i5 ← i3 + i4
    let i6 ← core.num.I64.rem_euclid i5 params.Q
    let i7 ← lift (IScalar.hcast .U32 i6)
    let a1 ← Array.update seen j i7
    ok (cont (iter1, a1))

/-- [glaze::centred::trial]: loop 5:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (seen : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, seen1) => centred.trial_loop3_loop0.body v i e ct0 iter1
      seen1)
    (iter, seen)

/-- [glaze::centred::trial]: loop body 6:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop3_loop1.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v i
    let i1 ← Array.index_usize a j
    let i2 ← Array.index_usize e j
    let i3 ← i1 - i2
    let i4 ← Array.index_usize ct0 j
    let i5 ← i3 + i4
    let i6 ← core.num.I64.rem_euclid i5 params.Q
    let i7 ← lift (IScalar.hcast .U32 i6)
    let a1 ← Array.update seen j i7
    ok (cont (iter1, a1))

/-- [glaze::centred::trial]: loop 6:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop3_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (seen : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, seen1) => centred.trial_loop3_loop1.body v i e ct0 iter1
      seen1)
    (iter, seen)

/-- [glaze::centred::trial]: loop body 4:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.trial_loop3.body
  (i : Std.I64) (i1 : Std.I64) (set : mldsa.params.Set)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (pick : steer.Pick)
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw) (pass : Bool)
  (ones : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw × Bool ×
    Std.Usize) (steer.Pick × Bool × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, pass, ones))
  | some i2 =>
    if i2 = 0#usize
    then
      let (e, d1) ← centred.noise d i1
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) t0 i2
      let ct0 ← ring.mul_sparse pick.c a
      let seen := Array.repeat 256#usize 0#u32
      let seen1 ←
        centred.trial_loop3_loop0 { start := 0#usize, «end» := 256#usize } v i2
          e ct0 seen
      let a1 ← mldsa.round.high_bits set seen1
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i2
      let hint ← mldsa.round.differences a1 a2
      let a3 ← mldsa.round.use_hints set hint seen1
      let a4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i2
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
      let i3 ← mldsa.round.weight hint
      let i4 ← lift (UScalar.cast .Usize i3)
      let ones1 ← ones + i4
      ok (cont (iter1, d1, pass && b, ones1))
    else
      let (e, d1) ← centred.noise d i
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) t0 i2
      let ct0 ← ring.mul_sparse pick.c a
      let seen := Array.repeat 256#usize 0#u32
      let seen1 ←
        centred.trial_loop3_loop1 { start := 0#usize, «end» := 256#usize } v i2
          e ct0 seen
      let a1 ← mldsa.round.high_bits set seen1
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i2
      let hint ← mldsa.round.differences a1 a2
      let a3 ← mldsa.round.use_hints set hint seen1
      let a4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i2
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
      let i3 ← mldsa.round.weight hint
      let i4 ← lift (UScalar.cast .Usize i3)
      let ones1 ← ones + i4
      ok (cont (iter1, d1, pass && b, ones1))

/-- [glaze::centred::trial]: loop 4:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.trial_loop3
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64) (i1 : Std.I64)
  (set : mldsa.params.Set) (d : draw.Draw)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (pick : steer.Pick)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (pass : Bool)
  (ones : Std.Usize) :
  Result (steer.Pick × Bool × Std.Usize)
  := do
  loop
    (fun (iter1, d1, pass1, ones1) => centred.trial_loop3.body i i1 set t0 pick
      v iter1 d1 pass1 ones1)
    (iter, d, pass, ones)

/-- [glaze::centred::trial]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.trial
  (table : steer.Table) (row : params.Row) (bd : Array Std.U8 64#usize)
  (r : Std.U16) :
  Result ((Bool × (Array Std.U8 64#usize)) × steer.Table)
  := do
  let k ← params.Format.k row.format
  let set ← params.Format.set row.format
  let s ← lift (Array.to_slice bd)
  let a ← list.name row
  let s1 ← lift (Array.to_slice a)
  let a1 ← lift (core.num.U16.to_le_bytes r)
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/rate") s3
  let mu := Array.repeat 64#usize 0#u8
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut mu)
  let (d1, s5) ← draw.Draw.fill d s4
  let x := alloc.vec.Vec.with_capacity (Array Std.U16 256#usize) k
  let a2 := Array.repeat 256#usize 0#i64
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a2 k
  let mu1 := to_slice_mut_back s5
  let (d2, x1) ←
    centred.trial_loop0 { start := 0#usize, «end» := k } row.cell_bits d1 x
  let (d3, t01) ← centred.trial_loop1 { start := 0#usize, «end» := k } d2 t0
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) t01
  let table1 ← steer.Table.set_t0 table v
  let s6 := alloc.vec.Vec.deref x1
  let o ← steer.steer_with_image table1 mu1 s6 row.signers
  match o with
  | none => let a3 := Array.repeat 64#usize 0#u8
            ok ((false, a3), table1)
  | some both =>
    let (pick, v1) := both
    let (y, d4) ← centred.noise d3 row.dev1
    let u ← steer.offset row.format pick
    let pass ←
      centred.trial_loop2 { start := 0#usize, «end» := 256#usize } row.format y
        u true
    let (pick1, pass1, ones) ←
      centred.trial_loop3 { start := 0#usize, «end» := k } row.dev2 row.dev0
        set d4 t01 pick v1 pass 0#usize
    if pass1
    then
      let i ← params.Format.omega row.format
      ok ((ones <= i, pick1.c_tilde), table1)
    else ok ((false, pick1.c_tilde), table1)

/-- [glaze::centred::rate]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.rate_loop.body
  (f : params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32) (i9 : Std.Usize)
  (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64) (bd : Array Std.U8 64#usize)
  (bytes : Std.Usize) (table : steer.Table) (count : Std.I64)
  (picks : alloc.vec.Vec Std.U8) (r : Std.Usize) :
  Result (ControlFlow (steer.Table × Std.I64 × (alloc.vec.Vec Std.U8) ×
    Std.Usize) (steer.Table × Std.I64 × (alloc.vec.Vec Std.U8)))
  := do
  if r < centred.TRIALS
  then
    let i13 ← centred.TRIALS - r
    let i14 ← lift (UScalar.hcast .I64 i13)
    let i15 ← count + i14
    if i15 >= i12
    then
      let i16 ← lift (UScalar.cast .U16 r)
      let ((pass, pick), table1) ←
        centred.trial table
          {
            format := f,
            t := i,
            n := i1,
            signers := i2,
            widths := a,
            dev1 := i3,
            dev2 := i4,
            b := i5,
            level := i6,
            chain := i7,
            cell_bits := i8,
            per_block := i9,
            number := i10,
            dev0 := i11,
            bar := i12
          } bd i16
      let i17 ← lift (IScalar.cast_fromBool .I64 pass)
      let count1 ← count + i17
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) pick
          { «end» := bytes }
      let picks1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 picks s
      let r1 ← r + 1#usize
      ok (cont (table1, count1, picks1, r1))
    else ok (done (table, count, picks))
  else ok (done (table, count, picks))

/-- [glaze::centred::rate]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.rate_loop
  (table : steer.Table) (f : params.Format) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : Std.Usize) (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64)
  (bd : Array Std.U8 64#usize) (bytes : Std.Usize) (count : Std.I64)
  (picks : alloc.vec.Vec Std.U8) (r : Std.Usize) :
  Result (steer.Table × Std.I64 × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (table1, count1, picks1, r1) => centred.rate_loop.body f i i1 i2 a i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 bd bytes table1 count1 picks1 r1)
    (table, count, picks, r)

/-- [glaze::centred::rate]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.rate
  (table : steer.Table) (row : params.Row) (bd : Array Std.U8 64#usize) :
  Result ((Option (Std.I64 × (Array Std.U8 64#usize))) × steer.Table)
  := do
  let s ← params.Format.set row.format
  let p ← mldsa.params.Set.params s
  let i ← centred.TRIALS * p.hash
  let picks := alloc.vec.Vec.with_capacity Std.U8 i
  let (table1, count, picks1) ←
    centred.rate_loop table row.format row.t row.n row.signers row.widths
      row.dev1 row.dev2 row.b row.level row.chain row.cell_bits row.per_block
      row.number row.dev0 row.bar bd p.hash 0#i64 picks 0#usize
  if count < row.bar
  then ok (none, table1)
  else
    let s1 := alloc.vec.Vec.deref picks1
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
    let x ← draw.labelled (Rust.toStr "glaze/rate-picks") s2
    let a ← mldsa.keccak.Xof.digest64 x
    ok (some (count, a), table1)

/-- [glaze::centred::name]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.name
  (row : params.Row) (bd : Array Std.U8 64#usize) (pd : Array Std.U8 64#usize)
  :
  Result (Array Std.U8 65#usize)
  := do
  let out := Array.repeat 65#usize row.number
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out
      { start := 1#usize }
  let a ← list.record row
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice bd)
  let s3 ← lift (Array.to_slice pd)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x ← draw.labelled (Rust.toStr "glaze/steer-name") s4
  let a1 ← mldsa.keccak.Xof.digest64 x
  let s5 ← lift (Array.to_slice a1)
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s5
  ok (index_mut_back s6)

/-- [glaze::centred::{impl core::clone::Clone for glaze::centred::Passed}::clone]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Passed.Insts.CoreCloneClone.clone
  (self : centred.Passed) : Result centred.Passed := do
  ok self

/-- Trait implementation: [glaze::centred::{impl core::clone::Clone for glaze::centred::Passed}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Passed.Insts.CoreCloneClone : core.clone.Clone centred.Passed := {
  clone := centred.Passed.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze::centred::{impl core::marker::Copy for glaze::centred::Passed}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Passed.Insts.CoreMarkerCopy : core.marker.Copy centred.Passed := {
  cloneInst := centred.Passed.Insts.CoreCloneClone
}

/-- [glaze::centred::{impl core::fmt::Debug for glaze::centred::Passed}::fmt]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Passed.Insts.CoreFmtDebug.fmt
  (self : centred.Passed) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugU8 self.row
  let dyn1 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 64#usize core.fmt.DebugU8) self.bd
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugShared (Array.Insts.CoreFmtDebug 64#usize
      core.fmt.DebugU8)) self.pd
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Passed") (Rust.toStr
    "row") dyn (Rust.toStr "bd") dyn1 (Rust.toStr "pd") dyn2

/-- Trait implementation: [glaze::centred::{impl core::fmt::Debug for glaze::centred::Passed}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Passed.Insts.CoreFmtDebug : core.fmt.Debug centred.Passed := {
  fmt := centred.Passed.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [glaze::centred::{impl core::marker::StructuralPartialEq for glaze::centred::Passed}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Passed.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq centred.Passed := {
}

/-- [glaze::centred::{impl core::cmp::PartialEq<glaze::centred::Passed> for glaze::centred::Passed}::eq]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Passed.Insts.CoreCmpPartialEqPassed.eq
  (self : centred.Passed) (other : centred.Passed) : Result Bool := do
  if self.row = other.row
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.bd
        other.bd
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.pd
        other.pd
    else ok false
  else ok false

/-- Trait implementation: [glaze::centred::{impl core::cmp::PartialEq<glaze::centred::Passed> for glaze::centred::Passed}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
impl_def centred.Passed.Insts.CoreCmpPartialEqPassed : core.cmp.PartialEq
  centred.Passed centred.Passed := {
  eq := centred.Passed.Insts.CoreCmpPartialEqPassed.eq
  ne := core.cmp.PartialEq.ne.trait_default
    centred.Passed.Insts.CoreCmpPartialEqPassed
}

/-- [glaze::centred::{impl core::cmp::Eq for glaze::centred::Passed}::assert_fields_are_eq]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Passed.Insts.CoreCmpEq.assert_fields_are_eq
  (self : centred.Passed) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze::centred::{impl core::cmp::Eq for glaze::centred::Passed}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Passed.Insts.CoreCmpEq : core.cmp.Eq centred.Passed := {
  partialEqInst := centred.Passed.Insts.CoreCmpPartialEqPassed
  assert_fields_are_eq := centred.Passed.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze::centred::{glaze::centred::Installed}::passed]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Installed.impl.passed
  (self : centred.Installed) : Result centred.Passed := do
  ok self.passed

/-- [glaze::centred::{glaze::centred::Installed}::name]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Installed.impl.name
  (self : centred.Installed) : Result (Array Std.U8 65#usize) := do
  ok self.name

/-- [glaze::centred::{impl core::clone::Clone for glaze::centred::Refused}::clone]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Refused.Insts.CoreCloneClone.clone
  (self : centred.Refused) : Result centred.Refused := do
  ok self

/-- Trait implementation: [glaze::centred::{impl core::clone::Clone for glaze::centred::Refused}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Refused.Insts.CoreCloneClone : core.clone.Clone centred.Refused
  := {
  clone := centred.Refused.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze::centred::{impl core::marker::Copy for glaze::centred::Refused}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Refused.Insts.CoreMarkerCopy : core.marker.Copy centred.Refused
  := {
  cloneInst := centred.Refused.Insts.CoreCloneClone
}

/-- [glaze::centred::{impl core::fmt::Debug for glaze::centred::Refused}::fmt]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Refused.Insts.CoreFmtDebug.fmt
  (self : centred.Refused) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | centred.Refused.Length => core.fmt.Formatter.write_str f (Rust.toStr "Length")
  | centred.Refused.Row => core.fmt.Formatter.write_str f (Rust.toStr "Row")
  | centred.Refused.Rate => core.fmt.Formatter.write_str f (Rust.toStr "Rate")

/-- Trait implementation: [glaze::centred::{impl core::fmt::Debug for glaze::centred::Refused}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Refused.Insts.CoreFmtDebug : core.fmt.Debug centred.Refused := {
  fmt := centred.Refused.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [glaze::centred::{impl core::marker::StructuralPartialEq for glaze::centred::Refused}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Refused.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq centred.Refused := {
}

/-- [glaze::centred::{impl core::cmp::PartialEq<glaze::centred::Refused> for glaze::centred::Refused}::eq]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Refused.Insts.CoreCmpPartialEqRefused.eq
  (self : centred.Refused) (other : centred.Refused) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze::centred::{impl core::cmp::PartialEq<glaze::centred::Refused> for glaze::centred::Refused}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
impl_def centred.Refused.Insts.CoreCmpPartialEqRefused : core.cmp.PartialEq
  centred.Refused centred.Refused := {
  eq := centred.Refused.Insts.CoreCmpPartialEqRefused.eq
  ne := core.cmp.PartialEq.ne.trait_default
    centred.Refused.Insts.CoreCmpPartialEqRefused
}

/-- [glaze::centred::{impl core::cmp::Eq for glaze::centred::Refused}::assert_fields_are_eq]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.Refused.Insts.CoreCmpEq.assert_fields_are_eq
  (self : centred.Refused) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze::centred::{impl core::cmp::Eq for glaze::centred::Refused}]
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.Refused.Insts.CoreCmpEq : core.cmp.Eq centred.Refused := {
  partialEqInst := centred.Refused.Insts.CoreCmpPartialEqRefused
  assert_fields_are_eq := centred.Refused.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze::centred::kept_for]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.kept_for
  (kept : Option centred.Passed) (number : Std.U8) (bd : Array Std.U8 64#usize)
  :
  Result (Option (Array Std.U8 64#usize))
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch kept
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.row = number
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 val.bd bd
      if b
      then ok (some val.pd)
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 64#usize) residual

/-- [glaze::centred::install]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.install
  («public» : fips.Public) (list1 : list.List) (number : Std.U8)
  (bytes : Slice Std.U8) (kept : Option centred.Passed) :
  Result (core.result.Result centred.Installed centred.Refused)
  := do
  let o ← centred.File.read bytes
  let r ← core.option.Option.ok_or o centred.Refused.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← list.row number
    let r1 ← core.option.Option.ok_or o1 centred.Refused.Row
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← params.Row.centred val1
      if b
      then
        let s ← list.List.impl.rows list1
        let b1 ← core.slice.Slice.contains core.cmp.PartialEqU8 s number
        if b1
        then
          let b2 ←
            core.cmp.PartialEq.ne.trait_default
              params.Format.Insts.CoreCmpPartialEqFormat val1.format
              «public».format
          if b2
          then ok (core.result.Result.Err centred.Refused.Row)
          else
            let bd ← centred.digest «public».rho bytes
            let d ← params.derive val1
            let table ← steer.Table.impl.centred «public» val1.dev2 d.cell val
            let o2 ← centred.kept_for kept number bd
            match o2 with
            | none =>
              let (o3, table1) ← centred.rate table val1 bd
              let r2 ← core.option.Option.ok_or o3 centred.Refused.Rate
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let (_, pd) := val2
                let v ←
                  alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
                    core.clone.CloneI64) «public».t0
                let table2 ← steer.Table.set_t0 table1 v
                let a ← centred.name val1 bd pd
                ok (core.result.Result.Ok
                  {
                    row := number,
                    tr := «public».tr,
                    table := table2,
                    «name» := a,
                    passed := { row := number, bd, pd }
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  centred.Installed (core.convert.FromSame centred.Refused)
                  residual
            | some pd =>
              let a ← centred.name val1 bd pd
              ok (core.result.Result.Ok
                {
                  row := number,
                  tr := «public».tr,
                  table,
                  «name» := a,
                  passed := { row := number, bd, pd }
                })
        else ok (core.result.Result.Err centred.Refused.Row)
      else ok (core.result.Result.Err centred.Refused.Row)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        centred.Installed (core.convert.FromSame centred.Refused) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      centred.Installed (core.convert.FromSame centred.Refused) residual

end glaze
