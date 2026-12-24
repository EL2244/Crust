-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedCholesky
import Rust.RimeEarned.Funs.CappedSpectrum
import Rust.RimeEarned.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::admit::{impl core::clone::Clone for rime_earned::admit::Product}::clone]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.Product.Insts.CoreCloneClone.clone
  (self : admit.Product) : Result admit.Product := do
  ok self

/-- Trait implementation: [rime_earned::admit::{impl core::clone::Clone for rime_earned::admit::Product}]
    Source: 'rime-earned/src/admit.rs' -/
@[reducible]
def _root_.rime_earned.admit.Product.Insts.CoreCloneClone : core.clone.Clone admit.Product := {
  clone := admit.Product.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::admit::{impl core::marker::Copy for rime_earned::admit::Product}]
    Source: 'rime-earned/src/admit.rs' -/
@[reducible]
def _root_.rime_earned.admit.Product.Insts.CoreMarkerCopy : core.marker.Copy admit.Product := {
  cloneInst := admit.Product.Insts.CoreCloneClone
}

/-- [rime_earned::admit::UNIT]
    Source: 'rime-earned/src/admit.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.admit.UNIT : Result admit.Product := do
  let i ← 1#u64 <<< 62#i32
  ok { v := i, x := (-62)#i64 }

/-- [rime_earned::admit::times]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.times (p : admit.Product) (y : Std.U64) : Result admit.Product := do
  let i ← lift (core.convert.num.FromU128U64.from p.v)
  let i1 ← lift (core.convert.num.FromU128U64.from y)
  let whole ← i * i1
  let i2 ← lift (core.num.U128.leading_zeros whole)
  let shift ← 65#u32 - i2
  let i3 ← whole >>> shift
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← I64.Insts.CoreConvertFromU32.from shift
  let i6 ← p.x + i5
  ok { v := i4, x := i6 }

/-- [rime_earned::admit::times_all]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.times_all_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (p : admit.Product) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × admit.Product)
    admit.Product)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some t =>
    let i ← Slice.index_usize y t
    let p1 ← admit.times p i
    ok (cont (iter1, p1))

/-- [rime_earned::admit::times_all]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.times_all_loop
  (iter : core.ops.range.Range Std.Usize) (p : admit.Product)
  (y : Slice Std.U64) :
  Result admit.Product
  := do
  loop
    (fun (iter1, p1) => admit.times_all_loop.body y iter1 p1)
    (iter, p)

/-- [rime_earned::admit::times_all]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.times_all
  (p : admit.Product) (y : Slice Std.U64) : Result admit.Product := do
  let i := Slice.len y
  admit.times_all_loop { start := 0#usize, «end» := i } p y

/-- [rime_earned::admit::reaches]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.reaches
  (v : Std.U64) (x : Std.I64) (fm : Std.U64) (y : Std.I64) : Result Bool := do
  let i ← lift (core.num.U64.leading_zeros fm)
  let lift1 ← i - 1#u32
  let i1 ← I64.Insts.CoreConvertFromU32.from lift1
  let other ← y - i1
  if x > other
  then ok true
  else if x = other
       then let i2 ← fm <<< lift1
            ok (v >= i2)
       else ok false

/-- [rime_earned::admit::slope]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.slope
  (chi : Std.U64) (b : Std.U64) (x : Std.U64) : Result Std.I64 := do
  let i ← lift (core.convert.num.FromU128U64.from chi)
  let i1 ← b * x
  let i2 ← lift (core.convert.num.FromU128U64.from i1)
  let i3 ← i * i2
  let i4 ← 1#u128 <<< 19#i32
  let be ← core.num.U128.div_ceil i3 i4
  let i5 ← 1#u128 <<< 40#i32
  massert (be < i5)
  ok (UScalar.hcast .I64 be)

/-- [rime_earned::admit::factors]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.factors_loop.body
  (al : Std.I64) (be : Std.I64) (spec : Array Std.U32 128#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    128#usize)) (Array Std.U64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize spec t
    let i1 ← I64.Insts.CoreConvertFromU32.from i
    let i2 ← be * i1
    let i3 ← al - i2
    let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdI64 i3 0#i64
    let i5 ← lift (IScalar.hcast .U64 i4)
    let a ← Array.update out t i5
    ok (cont (iter1, a))

/-- [rime_earned::admit::factors]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.factors_loop
  (iter : core.ops.range.Range Std.Usize) (al : Std.I64) (be : Std.I64)
  (spec : Array Std.U32 128#usize) (out : Array Std.U64 128#usize) :
  Result (Array Std.U64 128#usize)
  := do
  loop
    (fun (iter1, out1) => admit.factors_loop.body al be spec iter1 out1)
    (iter, out)

/-- [rime_earned::admit::factors]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.factors
  (al : Std.I64) (be : Std.I64) (spec : Array Std.U32 128#usize) :
  Result (Array Std.U64 128#usize)
  := do
  let out := Array.repeat 128#usize 0#u64
  admit.factors_loop { start := 0#usize, «end» := capped.spectrum.ROOTS } al be
    spec out

/-- [rime_earned::admit::positive]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.positive_loop.body
  (y : Array Std.U64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some t =>
    let i ← Array.index_usize y t
    ok (cont (iter1, all && (i > 0#u64)))

/-- [rime_earned::admit::positive]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.positive_loop
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.U64 128#usize)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => admit.positive_loop.body y iter1 all1)
    (iter, all)

/-- [rime_earned::admit::positive]:
    Source: 'rime-earned/src/admit.rs' -/
@[reducible]
def _root_.rime_earned.admit.positive (y : Array Std.U64 128#usize) : Result Bool := do
  admit.positive_loop { start := 0#usize, «end» := capped.spectrum.ROOTS } y
    true

/-- [rime_earned::admit::gains]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.gains_loop.body
  (be : Std.I64) (spec : Array Std.U32 128#usize)
  (y0 : Array Std.U64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (g : Array Std.I32 128#usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize) × Std.U128) ((Array Std.I32 128#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, sum))
  | some t =>
    let i ← lift (IScalar.hcast .U128 be)
    let i1 ← Array.index_usize spec t
    let i2 ← lift (core.convert.num.FromU128U32.from i1)
    let i3 ← i * i2
    let i4 ← i3 <<< 24#i32
    let i5 ← Array.index_usize y0 t
    let i6 ← lift (core.convert.num.FromU128U64.from i5)
    let x ← core.num.U128.div_ceil i4 i6
    let sum1 ← sum + x
    let i7 ← lift (UScalar.hcast .I32 x)
    let a ← Array.update g t i7
    ok (cont (iter1, a, sum1))

/-- [rime_earned::admit::gains]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.gains_loop
  (iter : core.ops.range.Range Std.Usize) (be : Std.I64)
  (spec : Array Std.U32 128#usize) (y0 : Array Std.U64 128#usize)
  (g : Array Std.I32 128#usize) (sum : Std.U128) :
  Result ((Array Std.I32 128#usize) × Std.U128)
  := do
  loop
    (fun (iter1, g1, sum1) => admit.gains_loop.body be spec y0 iter1 g1 sum1)
    (iter, g, sum)

/-- [rime_earned::admit::gains]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.gains
  (be : Std.I64) (spec : Array Std.U32 128#usize)
  (y0 : Array Std.U64 128#usize) :
  Result (Option (Array Std.I32 128#usize))
  := do
  let g := Array.repeat 128#usize 0#i32
  let (g1, sum) ←
    admit.gains_loop { start := 0#usize, «end» := capped.spectrum.ROOTS } be
      spec y0 g 0#u128
  let i ← 1#u128 <<< 31#i32
  if sum < i
  then ok (some g1)
  else ok none

/-- [rime_earned::admit::kernel]: loop body 1:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.kernel_loop0_loop0.body
  (g : Array Std.I32 128#usize) (row : Array Std.I32 128#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← Array.index_usize g t
    let i1 ← lift (core.convert.num.FromI64I32.from i)
    let i2 ← Array.index_usize row t
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [rime_earned::admit::kernel]: loop 1:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.kernel_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Array Std.I32 128#usize)
  (row : Array Std.I32 128#usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => admit.kernel_loop0_loop0.body g row iter1 sum1)
    (iter, sum)

/-- [rime_earned::admit::kernel]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.kernel_loop0.body
  (tables : capped.spectrum.Tables) (g : Array Std.I32 128#usize)
  (iter : core.ops.range.Range Std.Usize) (kr : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kr)
  | some j =>
    let row ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        128#usize)) tables.kernel j
    let sum ←
      admit.kernel_loop0_loop0
        { start := 0#usize, «end» := capped.spectrum.ROOTS } g row 0#i64
    let i ← 32#i64 * sum
    let a ← Array.update kr j i
    ok (cont (iter1, a))

/-- [rime_earned::admit::kernel]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.kernel_loop0
  (iter : core.ops.range.Range Std.Usize) (tables : capped.spectrum.Tables)
  (g : Array Std.I32 128#usize) (kr : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, kr1) => admit.kernel_loop0.body tables g iter1 kr1)
    (iter, kr)

/-- [rime_earned::admit::kernel]: loop body 2:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.kernel_loop1.body
  (iter : core.ops.range.Range Std.Usize) (kr : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kr)
  | some j =>
    let i ← Array.index_usize kr j
    let i1 ← 256#usize - j
    let i2 ← -. i
    let a ← Array.update kr i1 i2
    ok (cont (iter1, a))

/-- [rime_earned::admit::kernel]: loop 2:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.kernel_loop1
  (iter : core.ops.range.Range Std.Usize) (kr : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, kr1) => admit.kernel_loop1.body iter1 kr1)
    (iter, kr)

/-- [rime_earned::admit::kernel]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.kernel
  (tables : capped.spectrum.Tables) (g : Array Std.I32 128#usize) :
  Result (Array Std.I64 256#usize)
  := do
  let kr := Array.repeat 256#usize 0#i64
  let kr1 ←
    admit.kernel_loop0 { start := 0#usize, «end» := capped.spectrum.ROOTS }
      tables g kr
  admit.kernel_loop1 { start := 1#usize, «end» := capped.spectrum.ROOTS } kr1

/-- [rime_earned::admit::matrix]: loop body 1:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.matrix_loop0_loop0.body
  (kr : Array Std.I64 256#usize) («at» : Slice Std.U8) (m : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i1 ← Slice.index_usize «at» i
    let i2 ← Slice.index_usize «at» j
    let i3 ← i1 - i2
    let i4 ← lift (core.convert.num.FromUsizeU8.from i3)
    let i5 ← Array.index_usize kr i4
    let i6 ← m * i
    let i7 ← i6 + j
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) a
        i7
    let i9 ← i8 - i5
    let a1 := index_mut_back i9
    ok (cont (iter1, a1))

/-- [rime_earned::admit::matrix]: loop 1:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.matrix_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (kr : Array Std.I64 256#usize)
  («at» : Slice Std.U8) (m : Std.Usize) (a : alloc.vec.Vec Std.I64)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, a1) => admit.matrix_loop0_loop0.body kr «at» m i iter1 a1)
    (iter, a)

/-- [rime_earned::admit::matrix]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.matrix_loop0.body
  (kr : Array Std.I64 256#usize) («at» : Slice Std.U8) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← i + 1#usize
    let a1 ←
      admit.matrix_loop0_loop0 { start := 0#usize, «end» := i1 } kr «at» m a i
    let i2 ← 1#i64 <<< 60#i32
    let i3 ← lift (UScalar.hcast .I64 m)
    let i4 ← i3 <<< 36#i32
    let i5 ← i2 - i4
    let i6 ← m * i
    let i7 ← i6 + i
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        a1 i7
    let i9 ← i8 + i5
    let a2 := index_mut_back i9
    ok (cont (iter1, a2))

/-- [rime_earned::admit::matrix]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.matrix_loop0
  (iter : core.ops.range.Range Std.Usize) (kr : Array Std.I64 256#usize)
  («at» : Slice Std.U8) (m : Std.Usize) (a : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, a1) => admit.matrix_loop0.body kr «at» m iter1 a1)
    (iter, a)

/-- [rime_earned::admit::matrix]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.matrix
  (kr : Array Std.I64 256#usize) («at» : Slice Std.U8) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let m := Slice.len «at»
  let i ← m * m
  let a ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  admit.matrix_loop0 { start := 0#usize, «end» := m } kr «at» m a

/-- [rime_earned::admit::rows]: loop body 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop_body]
def _root_.rime_earned.admit.rows_loop.body
  (places : params.Places) (kr : Array Std.I64 256#usize)
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (p : admit.Product) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × admit.Product × Bool)
    (admit.Product × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, fine))
  | some r =>
    if fine
    then
      let i ← places.m * r
      let i1 ← r + 1#usize
      let i2 ← places.m * i1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i, «end» := i2 }
      let v1 ← admit.matrix kr s
      let s1 := alloc.vec.Vec.deref v1
      let o1 ← capped.cholesky.factor s1 places.m
      match o1 with
      | none => ok (cont (iter1, p, false))
      | some diagonal =>
        let s2 := alloc.vec.Vec.deref diagonal
        let p1 ← admit.times_all p s2
        ok (cont (iter1, p1, true))
    else ok (cont (iter1, p, false))

/-- [rime_earned::admit::rows]: loop 0:
    Source: 'rime-earned/src/admit.rs' -/
@[rust_loop]
def _root_.rime_earned.admit.rows_loop
  (places : params.Places) (iter : core.ops.range.Range Std.Usize)
  (p : admit.Product) (kr : Array Std.I64 256#usize) (v : alloc.vec.Vec Std.U8)
  (fine : Bool) :
  Result (admit.Product × Bool)
  := do
  loop
    (fun (iter1, p1, fine1) => admit.rows_loop.body places kr v iter1 p1 fine1)
    (iter, p, fine)

/-- [rime_earned::admit::rows]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.rows
  (p : admit.Product) (kr : Array Std.I64 256#usize) (places : params.Places) :
  Result (Option admit.Product)
  := do
  let i := alloc.vec.Vec.len places.at
  let i1 ← i / places.m
  let (p1, fine) ←
    admit.rows_loop places { start := 0#usize, «end» := i1 } p kr places.at
      true
  if fine
  then ok (some p1)
  else ok none

/-- [rime_earned::admit::{rime_earned::admit::Admit}::new]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.Admit.new (row : params.Row) : Result admit.Admit := do
  let i ← 1#i64 <<< 48#i32
  let i1 ← lift (UScalar.hcast .I64 row.a1)
  let i2 ← i1 <<< 33#i32
  let i3 ← i + i2
  let i4 ← 1#i64 <<< 48#i32
  let i5 ← lift (UScalar.hcast .I64 row.a2)
  let i6 ← i5 <<< 33#i32
  let i7 ← i4 + i6
  let i8 ← admit.slope row.chi row.b1 row.x1
  let i9 ← admit.slope row.chi row.bw row.x2
  let i10 ← admit.slope row.chi row.ba row.x2
  let i11 ← row.bb - row.ba
  let i12 ← admit.slope row.chi i11 row.x2
  let i13 ← I64.Insts.CoreConvertFromU32.from row.fe
  let i14 ← params.Row.l1 row
  let i15 ← params.Row.scored row
  ok
    {
      al1 := i3,
      al2 := i7,
      be1 := i8,
      be_w := i9,
      be_a := i10,
      be_d := i12,
      fm := row.fm,
      fe := i13,
      l1 := i14,
      scored := i15
    }

/-- [rime_earned::admit::{rime_earned::admit::Admit}::product]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.Admit.product
  (self : admit.Admit) (tables : capped.spectrum.Tables)
  (spec : Array Std.U32 128#usize) (places : params.Places) :
  Result (Option admit.Product)
  := do
  let y1 ← admit.factors self.al1 self.be1 spec
  let y0 ← admit.factors self.al2 self.be_a spec
  let yw ← admit.factors self.al2 self.be_w spec
  let b ← admit.positive y1
  if b
  then
    let b1 ← admit.positive y0
    if b1
    then
      let b2 ← admit.positive yw
      if b2
      then
        let o ← admit.gains self.be_d spec y0
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let kr ← admit.kernel tables val
          let s ← lift (Array.to_slice y1)
          let p ← admit.UNIT
          let p1 ← admit.times_all p s
          let s1 ← lift (Array.to_slice y0)
          let p2 ← admit.UNIT
          let p0 ← admit.times_all p2 s1
          let s2 ← lift (Array.to_slice yw)
          let p3 ← admit.UNIT
          let pw ← admit.times_all p3 s2
          let v ← alloc.vec.from_elem core.clone.CloneU64 p1.v self.l1
          let s3 := alloc.vec.Vec.deref v
          let p4 ← admit.UNIT
          let p5 ← admit.times_all p4 s3
          let v1 ← alloc.vec.from_elem core.clone.CloneU64 p0.v self.scored
          let s4 := alloc.vec.Vec.deref v1
          let both ← admit.times_all p5 s4
          let p6 ← admit.times both pw.v
          let o1 ← admit.rows p6 kr places
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i ← lift (UScalar.hcast .I64 self.l1)
            let i1 ← i * p1.x
            let i2 ← val1.x + i1
            let i3 ← lift (UScalar.hcast .I64 self.scored)
            let i4 ← i3 * p0.x
            let i5 ← i2 + i4
            let i6 ← i5 + pw.x
            ok (some { val1 with x := i6 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              admit.Product residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            admit.Product residual
      else ok none
    else ok none
  else ok none

/-- [rime_earned::admit::{rime_earned::admit::Admit}::admits]:
    Source: 'rime-earned/src/admit.rs' -/
def _root_.rime_earned.admit.Admit.admits
  (self : admit.Admit) (tables : capped.spectrum.Tables)
  (spec : Array Std.U32 128#usize) (places : params.Places) :
  Result Bool
  := do
  let i ← 48#usize * 128#usize
  let i1 ← self.l1 + self.scored
  let i2 ← i1 + 1#usize
  let i3 ← i * i2
  let i4 := alloc.vec.Vec.len places.at
  let i5 ← 30#usize * i4
  let unit ← i3 + i5
  let o ← admit.Admit.product self tables spec places
  match o with
  | none => ok false
  | some r =>
    let i6 ← lift (UScalar.hcast .I64 unit)
    let i7 ← i6 - self.fe
    admit.reaches r.v r.x self.fm i7

end rime_earned
