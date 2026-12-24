-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::hadamard::SYLVESTER]
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hadamard.SYLVESTER : Std.Usize := 256#usize

/-- [moulin_majority_full::hadamard::PALEY]
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.hadamard.PALEY : Std.Usize := 44#usize

/-- [moulin_majority_full::hadamard::ORDER]
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.hadamard.ORDER : Result Std.Usize := hadamard.PALEY * hadamard.SYLVESTER

/-- [moulin_majority_full::hadamard::LIFT]
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.hadamard.LIFT : Result Std.I64 := do
  let i ← field.P
  let i1 ← i <<< 15#i32
  ok (UScalar.hcast .I64 i1)

/-- [moulin_majority_full::hadamard::reduce]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.reduce_loop.body
  (held : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (block : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done block)
  | some i =>
    let i1 ← Slice.index_usize held i
    let i2 ← hadamard.LIFT
    let i3 ← lift (core.num.I64.wrapping_add i1 i2)
    let i4 ← lift (IScalar.hcast .U64 i3)
    let f ← field.Fp.reduce i4
    let s ← Slice.update block i f
    ok (cont (iter1, s))

/-- [moulin_majority_full::hadamard::reduce]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (block : Slice field.Fp)
  (held : Slice Std.I64) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, block1) => hadamard.reduce_loop.body held iter1 block1)
    (iter, block)

/-- [moulin_majority_full::hadamard::reduce]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.reduce
  (block : Slice field.Fp) (held : Slice Std.I64) :
  Result (Slice field.Fp)
  := do
  let i ← hadamard.ORDER
  hadamard.reduce_loop { start := 0#usize, «end» := i } block held

/-- [moulin_majority_full::hadamard::centre]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.centre_loop.body
  (block : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (held : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let f ← Slice.index_usize block i
    let i1 ← field.Fp.centred f
    let s ← Slice.update held i i1
    ok (cont (iter1, s))

/-- [moulin_majority_full::hadamard::centre]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.centre_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.I64)
  (block : Slice field.Fp) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, held1) => hadamard.centre_loop.body block iter1 held1)
    (iter, held)

/-- [moulin_majority_full::hadamard::centre]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.centre
  (held : Slice Std.I64) (block : Slice field.Fp) :
  Result (Slice Std.I64)
  := do
  let i ← hadamard.ORDER
  hadamard.centre_loop { start := 0#usize, «end» := i } held block

/-- [moulin_majority_full::hadamard::add_run]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.add_run_loop.body
  (sign : Std.I64) (run : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let i ← Slice.index_usize sums j
    let i1 ← Slice.index_usize run j
    let i2 ← lift (core.num.I64.wrapping_mul sign i1)
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let s ← Slice.update sums j i3
    ok (cont (iter1, s))

/-- [moulin_majority_full::hadamard::add_run]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.add_run_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64)
  (sign : Std.I64) (run : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => hadamard.add_run_loop.body sign run iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::hadamard::add_run]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[reducible]
def _root_.moulin_majority_full.hadamard.add_run
  (sums : Slice Std.I64) (sign : Std.I64) (run : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  hadamard.add_run_loop { start := 0#usize, «end» := hadamard.SYLVESTER } sums
    sign run

/-- [moulin_majority_full::hadamard::add_row]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.add_row_loop.body
  (signs : Array Std.I64 44#usize) (x : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some b =>
    let i ← Array.index_usize signs b
    let i1 ← hadamard.SYLVESTER * b
    let i2 ← b + 1#usize
    let i3 ← hadamard.SYLVESTER * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) x { start := i1, «end» := i3 }
    let sums1 ← hadamard.add_run sums i s
    ok (cont (iter1, sums1))

/-- [moulin_majority_full::hadamard::add_row]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64)
  (signs : Array Std.I64 44#usize) (x : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => hadamard.add_row_loop.body signs x iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::hadamard::add_row]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[reducible]
def _root_.moulin_majority_full.hadamard.add_row
  (sums : Slice Std.I64) (signs : Array Std.I64 44#usize) (x : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  hadamard.add_row_loop { start := 0#usize, «end» := hadamard.PALEY } sums
    signs x

/-- [moulin_majority_full::hadamard::FIELD]
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.hadamard.FIELD : Result Std.Usize := hadamard.PALEY - 1#usize

/-- [moulin_majority_full::hadamard::square]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.square_loop.body
  (x : Std.Usize) (y : Std.Usize) : Result (ControlFlow Std.Usize Bool) := do
  let i ← hadamard.FIELD
  if y < i
  then
    let i1 ← y * y
    let i2 ← hadamard.FIELD
    let i3 ← i1 % i2
    if i3 = x
    then ok (done true)
    else let y1 ← y + 1#usize
         ok (cont y1)
  else ok (done false)

/-- [moulin_majority_full::hadamard::square]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.square_loop (x : Std.Usize) (y : Std.Usize) : Result Bool := do
  loop
    (fun y1 => hadamard.square_loop.body x y1)
    y

/-- [moulin_majority_full::hadamard::square]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[reducible]
def _root_.moulin_majority_full.hadamard.square (x : Std.Usize) : Result Bool := do
  hadamard.square_loop x 1#usize

/-- [moulin_majority_full::hadamard::pal]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.pal (a : Std.Usize) (b : Std.Usize) : Result Std.I64 := do
  if a = b
  then ok 1#i64
  else
    if a = 0#usize
    then ok 1#i64
    else
      if b = 0#usize
      then ok (-1)#i64
      else
        let i ← hadamard.FIELD
        let i1 ← b + i
        let i2 ← i1 - a
        let i3 ← hadamard.FIELD
        let i4 ← i2 % i3
        let b1 ← hadamard.square i4
        if b1
        then ok 1#i64
        else ok (-1)#i64

/-- [moulin_majority_full::hadamard::row]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.row_loop.body
  (a : Std.Usize) (row : Array Std.I64 44#usize) (b : Std.Usize) :
  Result (ControlFlow ((Array Std.I64 44#usize) × Std.Usize) (Array Std.I64
    44#usize))
  := do
  if b < hadamard.PALEY
  then
    let i ← hadamard.pal a b
    let a1 ← Array.update row b i
    let b1 ← b + 1#usize
    ok (cont (a1, b1))
  else ok (done row)

/-- [moulin_majority_full::hadamard::row]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.row_loop
  (a : Std.Usize) (row : Array Std.I64 44#usize) (b : Std.Usize) :
  Result (Array Std.I64 44#usize)
  := do
  loop
    (fun (row1, b1) => hadamard.row_loop.body a row1 b1)
    (row, b)

/-- [moulin_majority_full::hadamard::row]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.row (a : Std.Usize) : Result (Array Std.I64 44#usize) := do
  let row := Array.repeat 44#usize 0#i64
  hadamard.row_loop a row 0#usize

/-- [moulin_majority_full::hadamard::table]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.table_loop.body
  (table : Array (Array Std.I64 44#usize) 44#usize) (a : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.I64 44#usize) 44#usize) × Std.Usize)
    (Array (Array Std.I64 44#usize) 44#usize))
  := do
  if a < hadamard.PALEY
  then
    let a1 ← hadamard.row a
    let a2 ← Array.update table a a1
    let a3 ← a + 1#usize
    ok (cont (a2, a3))
  else ok (done table)

/-- [moulin_majority_full::hadamard::table]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.table_loop
  (table : Array (Array Std.I64 44#usize) 44#usize) (a : Std.Usize) :
  Result (Array (Array Std.I64 44#usize) 44#usize)
  := do
  loop
    (fun (table1, a1) => hadamard.table_loop.body table1 a1)
    (table, a)

/-- [moulin_majority_full::hadamard::table]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.table : Result (Array (Array Std.I64 44#usize) 44#usize) := do
  let a := Array.repeat 44#usize 0#i64
  let table := Array.repeat 44#usize a
  hadamard.table_loop table 0#usize

/-- [moulin_majority_full::hadamard::PAL]
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.hadamard.PAL : Result (Array (Array Std.I64 44#usize) 44#usize) :=
  hadamard.table

/-- [moulin_majority_full::hadamard::paley]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.paley_loop.body
  (x : Slice Std.I64) (rows : Array (Array Std.I64 44#usize) 44#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← hadamard.SYLVESTER * a
    let i1 ← a + 1#usize
    let i2 ← hadamard.SYLVESTER * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) out
        { start := i, «end» := i2 }
    let a1 ← Array.index_usize rows a
    let s1 ← hadamard.add_row s a1 x
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [moulin_majority_full::hadamard::paley]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.paley_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : Slice Std.I64) (rows : Array (Array Std.I64 44#usize) 44#usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, out1) => hadamard.paley_loop.body x rows iter1 out1)
    (iter, out)

/-- [moulin_majority_full::hadamard::paley]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.paley
  (x : Slice Std.I64) (out : Slice Std.I64) : Result (Slice Std.I64) := do
  let rows ← hadamard.PAL
  hadamard.paley_loop { start := 0#usize, «end» := hadamard.PALEY } x out rows

/-- [moulin_majority_full::hadamard::butterflies]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.butterflies_loop.body
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.I64)
  (high : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    (Slice Std.I64)) ((Slice Std.I64) × (Slice Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some j =>
    let a ← Slice.index_usize low j
    let b ← Slice.index_usize high j
    let i ← lift (core.num.I64.wrapping_add a b)
    let s ← Slice.update low j i
    let i1 ← lift (core.num.I64.wrapping_sub a b)
    let s1 ← Slice.update high j i1
    ok (cont (iter1, s, s1))

/-- [moulin_majority_full::hadamard::butterflies]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.butterflies_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.I64)
  (high : Slice Std.I64) :
  Result ((Slice Std.I64) × (Slice Std.I64))
  := do
  loop
    (fun (iter1, low1, high1) => hadamard.butterflies_loop.body iter1 low1
      high1)
    (iter, low, high)

/-- [moulin_majority_full::hadamard::butterflies]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.butterflies
  (low : Slice Std.I64) (high : Slice Std.I64) :
  Result ((Slice Std.I64) × (Slice Std.I64))
  := do
  let i := Slice.len low
  hadamard.butterflies_loop { start := 0#usize, «end» := i } low high

/-- [moulin_majority_full::hadamard::layer]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.layer_loop.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some block =>
    let i ← 2#usize * len
    let i1 ← i * block
    let i2 ← 2#usize * len
    let i3 ← block + 1#usize
    let i4 ← i2 * i3
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) x
        { start := i1, «end» := i4 }
    let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut s len
    let (low1, high1) ← hadamard.butterflies low high
    let s1 := split_at_mut_back (low1, high1)
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [moulin_majority_full::hadamard::layer]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.layer_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64) (len : Std.Usize)
  :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, x1) => hadamard.layer_loop.body len iter1 x1)
    (iter, x)

/-- [moulin_majority_full::hadamard::layer]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.layer
  (x : Slice Std.I64) (len : Std.Usize) : Result (Slice Std.I64) := do
  let i := Slice.len x
  let i1 ← 2#usize * len
  let i2 ← i / i1
  hadamard.layer_loop { start := 0#usize, «end» := i2 } x len

/-- [moulin_majority_full::hadamard::sylvester]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.sylvester_loop.body
  (x : Slice Std.I64) (len : Std.Usize) :
  Result (ControlFlow ((Slice Std.I64) × Std.Usize) (Slice Std.I64))
  := do
  if len < hadamard.SYLVESTER
  then
    let x1 ← hadamard.layer x len
    let len1 ← len * 2#usize
    ok (cont (x1, len1))
  else ok (done x)

/-- [moulin_majority_full::hadamard::sylvester]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.sylvester_loop
  (x : Slice Std.I64) (len : Std.Usize) : Result (Slice Std.I64) := do
  loop
    (fun (x1, len1) => hadamard.sylvester_loop.body x1 len1)
    (x, len)

/-- [moulin_majority_full::hadamard::sylvester]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[reducible]
def _root_.moulin_majority_full.hadamard.sylvester (x : Slice Std.I64) : Result (Slice Std.I64) := do
  hadamard.sylvester_loop x 1#usize

/-- [moulin_majority_full::hadamard::mix]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.mix (x : Slice Std.I64) : Result (Slice Std.I64) := do
  let i := Slice.len x
  let i1 ← hadamard.ORDER
  massert (i = i1)
  let i2 ← hadamard.ORDER
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i2
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let x1 ← hadamard.sylvester x
  let (v1, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← hadamard.paley x1 s
  let v2 := deref_mut_back1 s1
  let out1 := deref_mut_back v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) out1
  let s2 := alloc.vec.Vec.deref v3
  core.slice.Slice.copy_from_slice core.marker.CopyI64 x1 s2

/-- [moulin_majority_full::hadamard::on_blocks]: loop body 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.hadamard.on_blocks_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp)
  (held : secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp) ×
    (secret.Secret (alloc.vec.Vec Std.I64))) (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) held
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← hadamard.ORDER
    let i1 ← i * b
    let i2 ← b + 1#usize
    let i3 ← hadamard.ORDER
    let i4 ← i3 * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) x { start := i1, «end» := i4 }
    let s2 ← hadamard.centre s s1
    let v1 := deref_mut_back1 s2
    let held1 := deref_mut_back v1
    let (v2, deref_mut_back2) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) held1
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
    let s4 ← hadamard.mix s3
    let i5 ← hadamard.ORDER
    let i6 ← i5 * b
    let i7 ← b + 1#usize
    let i8 ← hadamard.ORDER
    let i9 ← i8 * i7
    let (s5, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) x
        { start := i6, «end» := i9 }
    let v3 := deref_mut_back3 s4
    let held2 := deref_mut_back2 v3
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) held2
    let s6 := alloc.vec.Vec.deref v4
    let s7 ← hadamard.reduce s5 s6
    let x1 := index_mut_back s7
    ok (cont (iter1, x1, held2))

/-- [moulin_majority_full::hadamard::on_blocks]: loop 0:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.hadamard.on_blocks_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice field.Fp)
  (held : secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1, held1) => hadamard.on_blocks_loop.body iter1 x1 held1)
    (iter, x, held)

/-- [moulin_majority_full::hadamard::on_blocks]:
    Source: 'moulin/majority-full/src/hadamard.rs' -/
def _root_.moulin_majority_full.hadamard.on_blocks (x : Slice field.Fp) : Result (Slice field.Fp) := do
  let i ← hadamard.ORDER
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let held ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len x
  let i2 ← hadamard.ORDER
  let i3 ← i1 / i2
  hadamard.on_blocks_loop { start := 0#usize, «end» := i3 } x held

end moulin_majority_full
