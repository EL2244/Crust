-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Ledger
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.Vector
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::blame::gap]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.gap_loop0.body
  (z : Array (Array Std.I32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z_q : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z_q)
  | some i =>
    let a ← Array.index_usize z i
    let a1 ← mldsa.ring.lifted a
    let a2 ← Array.update z_q i a1
    ok (cont (iter1, a2))

/-- [nilas::blame::gap]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.gap_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.I32 256#usize) 5#usize)
  (z_q : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z_q1) => blame.gap_loop0.body z iter1 z_q1)
    (iter, z_q)

/-- [nilas::blame::gap]: loop body 1:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.gap_loop1.body
  (w : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16)
  (c : Array Std.U32 256#usize) (t : Array (Array Std.U32 256#usize) 6#usize)
  (az : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.I32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I32
    256#usize) 6#usize)) (Array (Array Std.I32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize w i
    let x ← vector.rotate a g
    let a1 ← Array.index_usize t i
    let a2 ← mldsa.ring.multiply c a1
    let x1 ← mldsa.ring.add_assign x a2
    let a3 ← Array.index_usize az i
    let x2 ← mldsa.ring.sub_assign x1 a3
    let a4 ← mldsa.ring.centred x2
    let a5 ← Array.update out i a4
    ok (cont (iter1, a5))

/-- [nilas::blame::gap]: loop 1:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.gap_loop1
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16)
  (c : Array Std.U32 256#usize) (t : Array (Array Std.U32 256#usize) 6#usize)
  (az : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.I32 256#usize) 6#usize) :
  Result (Array (Array Std.I32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => blame.gap_loop1.body w g c t az iter1 out1)
    (iter, out)

/-- [nilas::blame::gap]:
    Source: 'nilas/src/blame.rs' -/
def _root_.nilas.blame.gap
  (a : mldsa.ring.Matrix) (w : Array (Array Std.U32 256#usize) 6#usize)
  (g : Std.U16) (c : Array Std.U32 256#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize)
  (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (Array (Array Std.I32 256#usize) 6#usize)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let z_q := Array.repeat 5#usize a1
  let z_q1 ← blame.gap_loop0 { start := 0#usize, «end» := suite.L } z z_q
  let a2 := Array.repeat 256#usize 0#u32
  let az := Array.repeat 6#usize a2
  let s ← lift (Array.to_slice z_q1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut az)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let a3 := Array.repeat 256#usize 0#i32
  let out := Array.repeat 6#usize a3
  let az1 := to_slice_mut_back s2
  blame.gap_loop1 { start := 0#usize, «end» := suite.K } w g c t az1 out

/-- [nilas::blame::above]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.above_loop.body
  (p : Array Std.I32 256#usize) (bound : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some j =>
    let i ← Array.index_usize p j
    let i1 ← mldsa.ring.size i
    if i1 > bound
    then let n1 ← n + 1#u32
         ok (cont (iter1, n1))
    else ok (cont (iter1, n))

/-- [nilas::blame::above]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.above_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (bound : Std.U32) (n : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, n1) => blame.above_loop.body p bound iter1 n1)
    (iter, n)

/-- [nilas::blame::above]:
    Source: 'nilas/src/blame.rs' -/
@[reducible]
def _root_.nilas.blame.above
  (p : Array Std.I32 256#usize) (bound : Std.U32) : Result Std.U32 := do
  blame.above_loop { start := 0#usize, «end» := 256#usize } p bound 0#u32

/-- [nilas::blame::energy]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.energy_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize p j
    let i1 ← mldsa.ring.size i
    let x ← lift (UScalar.cast .U64 i1)
    let i2 ← x * x
    let sum1 ← sum + i2
    ok (cont (iter1, sum1))

/-- [nilas::blame::energy]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.energy_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => blame.energy_loop.body p iter1 sum1)
    (iter, sum)

/-- [nilas::blame::energy]:
    Source: 'nilas/src/blame.rs' -/
@[reducible]
def _root_.nilas.blame.energy (p : Array Std.I32 256#usize) : Result Std.U64 := do
  blame.energy_loop { start := 0#usize, «end» := 256#usize } p 0#u64

/-- [nilas::blame::square]:
    Source: 'nilas/src/blame.rs' -/
def _root_.nilas.blame.square (x : Std.U32) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← lift (UScalar.cast .U64 x)
  i * i1

/-- [nilas::blame::short_first]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.short_first_loop.body
  (row : params.Row) (z : Array (Array Std.I32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let a ← Array.index_usize z i
    let i1 ← blame.above a row.z_sup
    if i1 > 0#u32
    then ok (cont (iter1, false))
    else
      let a1 ← Array.index_usize z i
      let i2 ← blame.energy a1
      let i3 ← blame.square row.z_poly
      if i2 > i3
      then ok (cont (iter1, false))
      else ok (cont (iter1, good))

/-- [nilas::blame::short_first]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.short_first_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (z : Array (Array Std.I32 256#usize) 5#usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => blame.short_first_loop.body row z iter1 good1)
    (iter, good)

/-- [nilas::blame::short_first]:
    Source: 'nilas/src/blame.rs' -/
@[reducible]
def _root_.nilas.blame.short_first
  (row : params.Row) (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result Bool
  := do
  blame.short_first_loop { start := 0#usize, «end» := suite.L } row z true

/-- [nilas::blame::short_second]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.short_second_loop.body
  (row : params.Row) (e : Array (Array Std.I32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (large : Std.U32) (total : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U64)
    (params.Row × Std.U32 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, large, total))
  | some i =>
    let a ← Array.index_usize e i
    let i1 ← blame.above a row.e_sup
    let large1 ← large + i1
    let a1 ← Array.index_usize e i
    let i2 ← blame.energy a1
    let total1 ← total + i2
    ok (cont (iter1, large1, total1))

/-- [nilas::blame::short_second]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.short_second_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (e : Array (Array Std.I32 256#usize) 6#usize) (large : Std.U32)
  (total : Std.U64) :
  Result (params.Row × Std.U32 × Std.U64)
  := do
  loop
    (fun (iter1, large1, total1) => blame.short_second_loop.body row e iter1
      large1 total1)
    (iter, large, total)

/-- [nilas::blame::short_second]:
    Source: 'nilas/src/blame.rs' -/
def _root_.nilas.blame.short_second
  (row : params.Row) (e : Array (Array Std.I32 256#usize) 6#usize) :
  Result Bool
  := do
  let (row1, large, total) ←
    blame.short_second_loop { start := 0#usize, «end» := suite.K } row e 0#u32
      0#u64
  if large = 0#u32
  then let i ← blame.square row1.e_norm
       ok (total <= i)
  else ok false

/-- [nilas::blame::at_root]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.at_root_loop.body
  (p : Array Std.I32 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (re : Std.I64) (im : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (re, im))
  | some k =>
    let i ← Array.index_usize p k
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← 2#usize * j
    let i3 ← i2 + 1#usize
    let i4 ← k * i3
    let i5 ← ledger.cosine i4
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← i1 * i6
    let re1 ← re + i7
    let i8 ← Array.index_usize p k
    let i9 ← lift (IScalar.cast .I64 i8)
    let i10 ← 2#usize * j
    let i11 ← i10 + 1#usize
    let i12 ← k * i11
    let i13 ← i12 + 384#usize
    let i14 ← ledger.cosine i13
    let i15 ← lift (IScalar.cast .I64 i14)
    let i16 ← i9 * i15
    let im1 ← im + i16
    ok (cont (iter1, re1, im1))

/-- [nilas::blame::at_root]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.at_root_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (j : Std.Usize) (re : Std.I64) (im : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, re1, im1) => blame.at_root_loop.body p j iter1 re1 im1)
    (iter, re, im)

/-- [nilas::blame::at_root]:
    Source: 'nilas/src/blame.rs' -/
def _root_.nilas.blame.at_root
  (p : Array Std.I32 256#usize) (j : Std.Usize) : Result Std.U64 := do
  let (re, im) ←
    blame.at_root_loop { start := 0#usize, «end» := 256#usize } p j 32768#i64
      32768#i64
  let i ← re >>> 16#i32
  let a ← core.num.I64.unsigned_abs i
  let i1 ← im >>> 16#i32
  let b ← core.num.I64.unsigned_abs i1
  let i2 ← a * a
  let i3 ← b * b
  i2 + i3

/-- [nilas::blame::energy_at_root]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.energy_at_root_loop.body
  (e : Array (Array Std.I32 256#usize) 6#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ← Array.index_usize e i
    let i1 ← blame.at_root a j
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [nilas::blame::energy_at_root]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.energy_at_root_loop
  (iter : core.ops.range.Range Std.Usize)
  (e : Array (Array Std.I32 256#usize) 6#usize) (j : Std.Usize) (sum : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => blame.energy_at_root_loop.body e j iter1 sum1)
    (iter, sum)

/-- [nilas::blame::energy_at_root]:
    Source: 'nilas/src/blame.rs' -/
@[reducible]
def _root_.nilas.blame.energy_at_root
  (e : Array (Array Std.I32 256#usize) 6#usize) (j : Std.Usize) :
  Result Std.U64
  := do
  blame.energy_at_root_loop { start := 0#usize, «end» := suite.K } e j 0#u64

/-- [nilas::blame::flat]: loop body 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop_body]
def _root_.nilas.blame.flat_loop.body
  (row : params.Row) (e : Array (Array Std.I32 256#usize) 6#usize)
  (cost : Array Std.U64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← Array.index_usize cost j
    let i1 ← i + 4294967295#u64
    let weight ← i1 >>> 32#i32
    let i2 ← blame.energy_at_root e j
    let i3 ← lift (UScalar.cast .U64 row.v0)
    let i4 ← lift (UScalar.cast .U64 row.vs)
    let i5 ← i4 * weight
    let i6 ← i3 + i5
    let i7 ← suite.ROOT_FACTOR
    let i8 ← i7 * i6
    if i2 > i8
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [nilas::blame::flat]: loop 0:
    Source: 'nilas/src/blame.rs' -/
@[rust_loop]
def _root_.nilas.blame.flat_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (e : Array (Array Std.I32 256#usize) 6#usize)
  (cost : Array Std.U64 128#usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => blame.flat_loop.body row e cost iter1 good1)
    (iter, good)

/-- [nilas::blame::flat]:
    Source: 'nilas/src/blame.rs' -/
def _root_.nilas.blame.flat
  (row : params.Row) (c : Array Std.U32 256#usize)
  (e : Array (Array Std.I32 256#usize) 6#usize) :
  Result Bool
  := do
  let cost ← ledger.charge c
  blame.flat_loop { start := 0#usize, «end» := 128#usize } row e cost true

/-- [nilas::blame::plausible]:
    Source: 'nilas/src/blame.rs' -/
def _root_.nilas.blame.plausible
  (row : params.Row) (c : Array Std.U32 256#usize)
  (z : Array (Array Std.I32 256#usize) 5#usize)
  (e : Array (Array Std.I32 256#usize) 6#usize) :
  Result Bool
  := do
  let b ← blame.short_first row z
  if b
  then
    let b1 ← blame.short_second row e
    if b1
    then blame.flat row c e
    else ok false
  else ok false

end nilas
