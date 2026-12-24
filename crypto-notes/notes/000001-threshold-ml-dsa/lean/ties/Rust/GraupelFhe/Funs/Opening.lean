-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.Kernel
import Rust.GraupelFhe.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::opening::LIMBS]
    Source: 'graupel/fhe/src/opening.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.opening.LIMBS : Std.Usize := 6#usize

/-- [graupel_fhe::opening::DEGREE]
    Source: 'graupel/fhe/src/opening.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.opening.DEGREE : Result Std.Usize := 60#usize * kernel.ROW

/-- [graupel_fhe::opening::generator_log]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.generator_log_loop.body
  (base : Std.U64) (x : Std.U64) (r : Std.Usize) (p : Std.U64) (e : Std.Usize)
  :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← kernel.power_of_generator r e
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← kernel.powm base i1 p
  if i2 != x
  then let e1 ← e + 1#usize
       let i3 ← r - 1#usize
       massert (e1 < i3)
       ok (cont e1)
  else ok (done e)

/-- [graupel_fhe::opening::generator_log]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.generator_log_loop
  (base : Std.U64) (x : Std.U64) (r : Std.Usize) (p : Std.U64) (e : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun e1 => opening.generator_log_loop.body base x r p e1)
    e

/-- [graupel_fhe::opening::generator_log]:
    Source: 'graupel/fhe/src/opening.rs' -/
@[reducible]
def _root_.graupel_fhe.opening.generator_log
  (base : Std.U64) (x : Std.U64) (r : Std.Usize) (p : Std.U64) :
  Result Std.Usize
  := do
  opening.generator_log_loop base x r p 0#usize

/-- [graupel_fhe::opening::odd_log]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.odd_log_loop.body
  (base : Std.U64) (x : Std.U64) (p : Std.U64) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← lift (UScalar.cast .U64 k)
  let i1 ← kernel.powm base i p
  if i1 != x
  then let k1 ← k + 2#usize
       massert (k1 < 512#usize)
       ok (cont k1)
  else ok (done k)

/-- [graupel_fhe::opening::odd_log]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.odd_log_loop
  (base : Std.U64) (x : Std.U64) (p : Std.U64) (k : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun k1 => opening.odd_log_loop.body base x p k1)
    k

/-- [graupel_fhe::opening::odd_log]:
    Source: 'graupel/fhe/src/opening.rs' -/
@[reducible]
def _root_.graupel_fhe.opening.odd_log
  (base : Std.U64) (x : Std.U64) (p : Std.U64) : Result Std.Usize := do
  opening.odd_log_loop base x p 1#usize

/-- [graupel_fhe::opening::PRIMES]
    Source: 'graupel/fhe/src/opening.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.opening.PRIMES : Array Std.U64 6#usize :=
  Array.make 6#usize [
    232798721#u64, 234572801#u64, 232207361#u64, 231024641#u64, 236346881#u64,
    236938241#u64
    ]

/-- [graupel_fhe::opening::product_but]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.product_but_loop.body
  (skip : Std.U64) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (product : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some i =>
    let i1 ← Array.index_usize opening.PRIMES i
    if i1 != skip
    then
      let i2 ← Array.index_usize opening.PRIMES i
      let i3 ← i2 % m
      let product1 ← kernel.mulm product i3 m
      ok (cont (iter1, product1))
    else ok (cont (iter1, product))

/-- [graupel_fhe::opening::product_but]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.product_but_loop
  (iter : core.ops.range.Range Std.Usize) (skip : Std.U64) (m : Std.U64)
  (product : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, product1) => opening.product_but_loop.body skip m iter1
      product1)
    (iter, product)

/-- [graupel_fhe::opening::product_but]:
    Source: 'graupel/fhe/src/opening.rs' -/
@[reducible]
def _root_.graupel_fhe.opening.product_but (skip : Std.U64) (m : Std.U64) : Result Std.U64 := do
  opening.product_but_loop { start := 0#usize, «end» := opening.LIMBS } skip m
    1#u64

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::new]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.new_loop0.body
  (a : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some r =>
    let i ← r / 10#usize
    let i1 ← i + a
    let i2 ← i1 % 6#usize
    let i3 ← i2 * 10#usize
    let i4 ← r % 10#usize
    let i5 ← i4 + b
    let i6 ← i5 % 10#usize
    let i7 ← i3 + i6
    let rows1 ← alloc.vec.Vec.push rows i7
    ok (cont (iter1, rows1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::new]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.new_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Std.Usize)
  (rows : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, rows1) => opening.Limb.new_loop0.body a b iter1 rows1)
    (iter, rows)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::new]: loop body 1:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.new_loop1.body
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (order : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some j =>
    let i ← kernel.exponent j
    let i1 ← i * k
    let i2 ← kernel.entry i1
    let i3 ← lift (UScalar.cast .U8 i2)
    let a ← Array.update order j i3
    ok (cont (iter1, a))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::new]: loop 1:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.new_loop1
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (order : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, order1) => opening.Limb.new_loop1.body k iter1 order1)
    (iter, order)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::new]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.new (p : Std.U64) : Result opening.Limb := do
  let s ←
    lift (Array.to_slice (Array.make 3#usize [ 5#usize, 7#usize, 11#usize ]))
  let big ← kernel.Tables.new s p
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 7#usize, 11#usize ]))
  let small ← kernel.Tables.new s1 p
  let k ← opening.odd_log small.psi big.psi p
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      small.omega 0#usize
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      big.omega 1#usize
  let a ← opening.generator_log i i1 7#usize p
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      small.omega 1#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      big.omega 2#usize
  let b ← opening.generator_log i2 i3 11#usize p
  let order := Array.repeat 256#usize 0#u8
  let rows ←
    opening.Limb.new_loop0 { start := 0#usize, «end» := 60#usize } a b
      (alloc.vec.Vec.new Std.Usize)
  let order1 ←
    opening.Limb.new_loop1 { start := 0#usize, «end» := kernel.ROW } k order
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ 7#usize, 11#usize ]))
  let p1 ← kernel.portable.Portable.new s2 p
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let p2 ← kernel.portable.Portable.new s3 p
  let i4 ← opening.product_but p p
  let i5 ← kernel.invm i4 p
  ok { whole := p1, rows, order := order1, row := p2, crt := i5 }

/-- [graupel_fhe::opening::scatter]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.scatter_loop.body
  (slots : Slice Std.U32) (order : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    let i ← Slice.index_usize slots j
    let i1 ← Array.index_usize order j
    let i2 ← lift (UScalar.cast .Usize i1)
    let s ← Slice.update row i2 i
    ok (cont (iter1, s))

/-- [graupel_fhe::opening::scatter]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.scatter_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (slots : Slice Std.U32) (order : Array Std.U8 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => opening.scatter_loop.body slots order iter1 row1)
    (iter, row)

/-- [graupel_fhe::opening::scatter]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.scatter
  (row : Slice Std.U32) (slots : Slice Std.U32)
  (order : Array Std.U8 256#usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  massert (i = kernel.ROW)
  let i1 := Slice.len slots
  massert (i1 = kernel.ROW)
  opening.scatter_loop { start := 0#usize, «end» := kernel.ROW } row slots
    order

/-- [graupel_fhe::opening::zeros]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.zeros
  (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v

/-- [graupel_fhe::opening::gather]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.gather_loop.body
  (row : Slice Std.U32) (order : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize order j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Slice.index_usize row i1
    let s ← Slice.update out j i2
    ok (cont (iter1, s))

/-- [graupel_fhe::opening::gather]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.gather_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (row : Slice Std.U32) (order : Array Std.U8 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.gather_loop.body row order iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::gather]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.gather
  (out : Slice Std.U32) (row : Slice Std.U32) (order : Array Std.U8 256#usize)
  :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  massert (i = kernel.ROW)
  let i1 := Slice.len row
  massert (i1 = kernel.ROW)
  opening.gather_loop { start := 0#usize, «end» := kernel.ROW } out row order

/-- [graupel_fhe::opening::STRIDE]
    Source: 'graupel/fhe/src/opening.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.opening.STRIDE : Std.Usize := 16#usize

/-- [graupel_fhe::opening::LOCK_KEY_LEN]
    Source: 'graupel/fhe/src/opening.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.opening.LOCK_KEY_LEN : Result Std.Usize := 60#usize * opening.STRIDE

/-- [graupel_fhe::opening::COLUMN]
    Source: 'graupel/fhe/src/opening.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.opening.COLUMN : Result Std.Usize := do
  let i ← opening.LOCK_KEY_LEN
  i / 4#usize

/-- [graupel_fhe::opening::placed]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.placed («at» : Std.Usize) : Result Std.Usize := do
  let i ← «at» / opening.STRIDE
  i * kernel.ROW

/-- [graupel_fhe::opening::read_limb]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.read_limb_loop.body
  (all : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run =>
    let «at» ← run * opening.STRIDE
    let i ← run * opening.STRIDE
    let «from» ← opening.placed i
    let i1 ← «at» + opening.STRIDE
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := «at», «end» := i1 }
    let i2 ← «from» + opening.STRIDE
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) all { start := «from», «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::read_limb]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.read_limb_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (all : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.read_limb_loop.body all iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::read_limb]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.read_limb
  (out : Slice Std.U32) (all : Slice Std.U32) : Result (Slice Std.U32) := do
  let i ← opening.LOCK_KEY_LEN
  let i1 ← i / opening.STRIDE
  opening.read_limb_loop { start := 0#usize, «end» := i1 } out all

/-- [graupel_fhe::opening::residue]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.residue
  (x : Std.I64) (p : Std.U64) (reciprocal : Std.U64) : Result Std.U32 := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← reciprocal / 4#u64
  let i2 ← i1 + 1#u64
  let i3 ← i2 * p
  let y ← lift (core.num.U64.wrapping_add i i3)
  let i4 ← lift (UScalar.cast .U128 y)
  let i5 ← lift (UScalar.cast .U128 reciprocal)
  let i6 ← lift (core.num.U128.wrapping_mul i4 i5)
  let i7 ← i6 >>> 64#i32
  let quotient ← lift (UScalar.cast .U64 i7)
  let i8 ← lift (core.num.U64.wrapping_mul quotient p)
  let i9 ← lift (core.num.U64.wrapping_sub y i8)
  let rest ← lift (UScalar.cast .U32 i9)
  let i10 ← lift (UScalar.cast .U32 p)
  let i11 ← lift (core.num.U32.wrapping_sub rest i10)
  core.cmp.Ord.min.trait_default core.cmp.OrdU32 rest i11

/-- [graupel_fhe::opening::reduce]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.reduce_loop.body
  (x : Slice Std.I64) (p : Std.U64) (reciprocal : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← opening.residue i1 p reciprocal
    let s ← Slice.update out i i2
    ok (cont (iter1, s))

/-- [graupel_fhe::opening::reduce]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (x : Slice Std.I64) (p : Std.U64) (reciprocal : Std.U64) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.reduce_loop.body x p reciprocal iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::reduce]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.reduce
  (out : Slice Std.U32) (x : Slice Std.I64) (p : Std.U64) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  let i1 := Slice.len out
  massert (i >= i1)
  let reciprocal ← core.num.U64.MAX / p
  let i2 := Slice.len out
  opening.reduce_loop { start := 0#usize, «end» := i2 } out x p reciprocal

/-- [graupel_fhe::opening::scaled]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.scaled_loop.body
  (den : Std.U64) (rest : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Array.index_usize opening.PRIMES i
    let i1 ← den / 2#u64
    let i2 ← i1 % p
    let i3 ← i2 + p
    let i4 ← rest % p
    let i5 ← i3 - i4
    let i6 ← i5 % p
    let i7 ← kernel.invm den p
    let i8 ← kernel.mulm i6 i7 p
    let a ← Array.update out i i8
    ok (cont (iter1, a))

/-- [graupel_fhe::opening::scaled]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (den : Std.U64) (rest : Std.U64)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, out1) => opening.scaled_loop.body den rest iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::scaled]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.scaled
  (num : Std.U64) (den : Std.U64) : Result (Array Std.U64 6#usize) := do
  let i ← opening.product_but 0#u64 den
  let i1 ← num % den
  let i2 ← kernel.mulm i i1 den
  let i3 ← den / 2#u64
  let i4 ← i2 + i3
  let rest ← i4 % den
  let out := Array.repeat 6#usize 0#u64
  opening.scaled_loop { start := 0#usize, «end» := opening.LIMBS } den rest out

/-- [graupel_fhe::opening::add_fractions]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.add_fractions_loop.body
  (y : Slice Std.U32) (high : Std.U128) (low : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Slice.index_usize y t
    let y1 ← lift (UScalar.cast .U128 i)
    let i1 ← Slice.index_usize out t
    let i2 ← lift (core.num.U128.wrapping_mul y1 high)
    let i3 ← lift (core.num.U128.wrapping_add i1 i2)
    let i4 ← lift (core.num.U128.wrapping_mul y1 low)
    let i5 ← i4 >>> 64#i32
    let i6 ← lift (core.num.U128.wrapping_add i3 i5)
    let s ← Slice.update out t i6
    ok (cont (iter1, s))

/-- [graupel_fhe::opening::add_fractions]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.add_fractions_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U128)
  (y : Slice Std.U32) (high : Std.U128) (low : Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, out1) => opening.add_fractions_loop.body y high low iter1
      out1)
    (iter, out)

/-- [graupel_fhe::opening::add_fractions]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.add_fractions
  (out : Slice Std.U128) (y : Slice Std.U32) (p : Std.U64) :
  Result (Slice Std.U128)
  := do
  let i := Slice.len y
  let i1 := Slice.len out
  massert (i >= i1)
  let i2 ← lift (UScalar.cast .U128 p)
  let high ← core.num.U128.MAX / i2
  let i3 ← lift (UScalar.cast .U128 p)
  let i4 ← core.num.U128.MAX % i3
  let i5 ← i4 + 1#u128
  let i6 ← i5 <<< 64#i32
  let i7 ← lift (UScalar.cast .U128 p)
  let low ← i6 / i7
  let i8 := Slice.len out
  opening.add_fractions_loop { start := 0#usize, «end» := i8 } out y high low

/-- [graupel_fhe::opening::sum_fractions]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.sum_fractions_loop.body
  (y : Slice Std.U32) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U128))) (zeroize.Zeroizing (alloc.vec.Vec Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) out
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i1 ← i * n
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) y
        { start := i1 }
    let i2 ← Array.index_usize opening.PRIMES i
    let s2 ← opening.add_fractions s s1 i2
    let v1 := deref_mut_back1 s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::sum_fractions]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.sum_fractions_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U32) (n : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (iter1, out1) => opening.sum_fractions_loop.body y n iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::sum_fractions]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.sum_fractions
  (y : Slice Std.U32) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  let i := Slice.len y
  let n ← i / opening.LIMBS
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)) v
  opening.sum_fractions_loop { start := 0#usize, «end» := opening.LIMBS } y n
    out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::slots]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.slots_loop.body
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 256#usize)
  (a1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v r
    let «at» ← i * kernel.ROW
    let i1 ← r * kernel.ROW
    let i2 ← r + 1#usize
    let i3 ← i2 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i1, «end» := i3 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) a1
    let i4 ← «at» + kernel.ROW
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := «at», «end» := i4 }
    let s2 ← opening.gather s s1 a
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::slots]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.slots_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 256#usize) (out : Slice Std.U32)
  (a1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.Limb.slots_loop.body v a a1 iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::slots]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.slots
  (self : opening.Limb) (out : Slice Std.U32) (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← opening.DEGREE
  let a ← opening.zeros i
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) a
  let i1 := Slice.len x
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) v { «end» := i1 }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s x
  let v1 := index_mut_back s1
  let a1 := deref_mut_back v1
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) a1
  let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ← kernel.portable.Portable.ntt self.whole s2
  let v3 := deref_mut_back2 s3
  let a2 := deref_mut_back1 v3
  let out1 ←
    opening.Limb.slots_loop { start := 0#usize, «end» := 60#usize } self.rows
      self.order out a2
  let i2 ← kernel.portable.Portable.impl.r self.whole
  kernel.portable.Portable.smul self.whole out1 i2

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::coefficients]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.coefficients_loop.body
  (self : opening.Limb) (v : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (opening.Limb × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.rows r
    let «at» ← i * kernel.ROW
    let i1 ← «at» + kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := «at», «end» := i1 }
    let i2 ← r * kernel.ROW
    let i3 ← r + 1#usize
    let i4 ← i3 * kernel.ROW
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i2, «end» := i4 }
    let s2 ← opening.scatter s s1 self.order
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::coefficients]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.coefficients_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Limb)
  (out : Slice Std.U32) (v : Slice Std.U32) :
  Result (opening.Limb × (Slice Std.U32))
  := do
  loop
    (fun (iter1, out1) => opening.Limb.coefficients_loop.body self v iter1
      out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::coefficients]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.coefficients
  (self : opening.Limb) (out : Slice Std.U32) (v : Slice Std.U32)
  (scale : Std.U64) :
  Result (Slice Std.U32)
  := do
  let (self1, out1) ←
    opening.Limb.coefficients_loop { start := 0#usize, «end» := 60#usize } self
      out v
  let p ← kernel.portable.Portable.impl.p self1.whole
  let i ← kernel.portable.Portable.impl.r self1.whole
  let i1 ← kernel.invm i p
  let i2 ← kernel.mulm i1 scale p
  kernel.portable.Portable.intt self1.whole out1 i2

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiplier]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.multiplier
  (self : opening.Limb) (out : Slice Std.U32) (a : Slice Std.I64)
  (scale : Std.U64) :
  Result (Slice Std.U32)
  := do
  let p ← kernel.portable.Portable.impl.p self.row
  let out1 ← opening.reduce out a p
  let out2 ← kernel.portable.Portable.ntt self.row out1
  let i ← kernel.portable.Portable.impl.r self.row
  let i1 ← scale % p
  let i2 ← kernel.mulm i i1 p
  let i3 ← kernel.mulm i2 self.crt p
  kernel.portable.Portable.smul self.row out2 i3

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multipliers]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.multipliers_loop.body
  (self : opening.Limb) (a : Slice (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (scale : Slice Std.U64) (columns : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← x * kernel.ROW
    let i1 ← x + 1#usize
    let i2 ← i1 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i, «end» := i2 }
    let i3 ← x / columns
    let v ← Slice.index_usize a i3
    let i4 ← x % columns
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) v i4
    let s1 := alloc.vec.Vec.deref v1
    let i5 ← x % columns
    let i6 ← Slice.index_usize scale i5
    let s2 ← opening.Limb.multiplier self s s1 i6
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multipliers]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.multipliers_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Limb)
  (out : Slice Std.U32) (a : Slice (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (scale : Slice Std.U64) (columns : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.Limb.multipliers_loop.body self a scale
      columns iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multipliers]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.multipliers
  (self : opening.Limb) (out : Slice Std.U32)
  (a : Slice (alloc.vec.Vec (alloc.vec.Vec Std.I64))) (scale : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  let columns := Slice.len scale
  let i := Slice.len out
  let i1 ← i / kernel.ROW
  opening.Limb.multipliers_loop { start := 0#usize, «end» := i1 } self out a
    scale columns

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::columns]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.columns_loop.body
  (self : opening.Limb)
  (vectors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some column =>
    let i ← column % 4#usize
    let i1 ← opening.COLUMN
    let i2 ← i * i1
    let «from» ← «at» + i2
    let i3 ← column * kernel.ROW
    let i4 ← column * kernel.ROW
    let i5 ← opening.COLUMN
    let i6 ← i4 + i5
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) x
        { start := i3, «end» := i6 }
    let i7 ← column / 4#usize
    let z ← Slice.index_usize vectors i7
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i8 ← opening.COLUMN
    let i9 ← «from» + i8
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := «from», «end» := i9 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let x1 := index_mut_back s2
    let i10 ← column * kernel.ROW
    let i11 ← column + 1#usize
    let i12 ← i11 * kernel.ROW
    let (s3, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) x1
        { start := i10, «end» := i12 }
    let s4 ← kernel.portable.Portable.ntt self.row s3
    let x2 := index_mut_back1 s4
    ok (cont (iter1, x2))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::columns]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.columns_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Limb)
  (x : Slice Std.U32)
  (vectors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => opening.Limb.columns_loop.body self vectors «at» iter1
      x1)
    (iter, x)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::columns]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.columns
  (self : opening.Limb) (x : Slice Std.U32)
  (vectors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  («at» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len x
  let i1 ← i / kernel.ROW
  opening.Limb.columns_loop { start := 0#usize, «end» := i1 } self x vectors
    «at»

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiply_row]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.multiply_row_loop.body
  (self : opening.Limb) (values : Slice Std.U32) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (opening.Limb × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some column =>
    let i ← column * kernel.ROW
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values
        { start := i }
    let i1 ← column * kernel.ROW
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) x
        { start := i1 }
    let out1 ← kernel.portable.Portable.mac self.row out s s1
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiply_row]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.multiply_row_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Limb)
  (out : Slice Std.U32) (values : Slice Std.U32) (x : Slice Std.U32) :
  Result (opening.Limb × (Slice Std.U32))
  := do
  loop
    (fun (iter1, out1) => opening.Limb.multiply_row_loop.body self values x
      iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiply_row]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.multiply_row
  (self : opening.Limb) (out : Slice Std.U32) (values : Slice Std.U32)
  (x : Slice Std.U32) (columns : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let (self1, out1) ←
    opening.Limb.multiply_row_loop { start := 0#usize, «end» := columns } self
      out values x
  kernel.portable.Portable.intt self1.row out1 1#u64

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiply_rows]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Limb.multiply_rows_loop.body
  (self : opening.Limb) (values : Slice Std.U32) (x : Slice Std.U32)
  (columns : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← r * kernel.ROW
    let i1 ← r + 1#usize
    let i2 ← i1 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i, «end» := i2 }
    let i3 ← columns * kernel.ROW
    let i4 ← r * i3
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values
        { start := i4 }
    let s2 ← opening.Limb.multiply_row self s s1 x columns
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiply_rows]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Limb.multiply_rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Limb)
  (out : Slice Std.U32) (values : Slice Std.U32) (x : Slice Std.U32)
  (columns : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.Limb.multiply_rows_loop.body self values x
      columns iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Limb}::multiply_rows]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Limb.multiply_rows
  (self : opening.Limb) (out : Slice Std.U32) (values : Slice Std.U32)
  (x : Slice Std.U32) (columns : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len out
  let i1 ← i / kernel.ROW
  opening.Limb.multiply_rows_loop { start := 0#usize, «end» := i1 } self out
    values x columns

/-- [graupel_fhe::opening::limbs]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.limbs : Result (Array opening.Limb 6#usize) := do
  let i ← Array.index_usize opening.PRIMES 0#usize
  let l ← opening.Limb.new i
  let i1 ← Array.index_usize opening.PRIMES 1#usize
  let l1 ← opening.Limb.new i1
  let i2 ← Array.index_usize opening.PRIMES 2#usize
  let l2 ← opening.Limb.new i2
  let i3 ← Array.index_usize opening.PRIMES 3#usize
  let l3 ← opening.Limb.new i3
  let i4 ← Array.index_usize opening.PRIMES 4#usize
  let l4 ← opening.Limb.new i4
  let i5 ← Array.index_usize opening.PRIMES 5#usize
  let l5 ← opening.Limb.new i5
  ok (Array.make 6#usize [ l, l1, l2, l3, l4, l5 ])

/-- [graupel_fhe::opening::column]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.column_loop.body
  (k : Slice (Array Std.U64 6#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize k j
    let i1 ← Array.index_usize a i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::column]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.column_loop
  (iter : core.ops.range.Range Std.Usize) (k : Slice (Array Std.U64 6#usize))
  (i : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => opening.column_loop.body k i iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::column]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.column
  (k : Slice (Array Std.U64 6#usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i1 := Slice.len k
  opening.column_loop { start := 0#usize, «end» := i1 } k i (alloc.vec.Vec.new
    Std.U64)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::new]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.new : Result opening.Ring := do
  let a ← opening.limbs
  ok a

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::from_residues]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.from_residues_loop.body
  (x : Slice Std.U32) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : opening.Ring) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Array.index_usize self i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.DEGREE
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i2, «end» := i5 }
    let i6 ← i * n
    let i7 ← i + 1#usize
    let i8 ← i7 * n
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := i6, «end» := i8 }
    let s2 ← opening.Limb.slots l s s1
    let v1 := index_mut_back s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, self, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::from_residues]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.from_residues_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (x : Slice Std.U32) (n : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, self1, out1) => opening.Ring.from_residues_loop.body x n iter1
      self1 out1)
    (iter, self, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::from_residues]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.from_residues
  (self : opening.Ring) (x : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len x
  let n ← i / opening.LIMBS
  let i1 ← opening.DEGREE
  let i2 ← opening.LIMBS * i1
  let out ← opening.zeros i2
  opening.Ring.from_residues_loop { start := 0#usize, «end» := opening.LIMBS }
    self x n out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::from_integers]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.from_integers_loop.body
  (x : Slice Std.I64) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (residues : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done residues)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) residues
    let i1 ← i * n
    let i2 ← i + 1#usize
    let i3 ← i2 * n
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let i4 ← Array.index_usize opening.PRIMES i
    let s1 ← opening.reduce s x i4
    let v1 := index_mut_back s1
    let residues1 := deref_mut_back v1
    ok (cont (iter1, residues1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::from_integers]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.from_integers_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64) (n : Std.Usize)
  (residues : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, residues1) => opening.Ring.from_integers_loop.body x n iter1
      residues1)
    (iter, residues)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::from_integers]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.from_integers
  (self : opening.Ring) (x : Slice Std.I64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let n := Slice.len x
  let i := Slice.len x
  let i1 ← opening.LIMBS * i
  let residues ← opening.zeros i1
  let residues1 ←
    opening.Ring.from_integers_loop
      { start := 0#usize, «end» := opening.LIMBS } x n residues
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) residues1
  let s := alloc.vec.Vec.deref v
  opening.Ring.from_residues self s

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::coefficients]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.coefficients_loop.body
  (v : Slice Std.U32) (scale : Array Std.U64 6#usize)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Array.index_usize self i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.DEGREE
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v1 { start := i2, «end» := i5 }
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let i8 ← i + 1#usize
    let i9 ← opening.DEGREE
    let i10 ← i8 * i9
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i7, «end» := i10 }
    let i11 ← Array.index_usize scale i
    let s2 ← opening.Limb.coefficients l s s1 i11
    let v2 := index_mut_back s2
    let out1 := deref_mut_back v2
    ok (cont (iter1, self, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::coefficients]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.coefficients_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (v : Slice Std.U32) (scale : Array Std.U64 6#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, self1, out1) => opening.Ring.coefficients_loop.body v scale
      iter1 self1 out1)
    (iter, self, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::coefficients]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.coefficients
  (self : opening.Ring) (v : Slice Std.U32) (scale : Array Std.U64 6#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← opening.DEGREE
  let i1 ← opening.LIMBS * i
  let out ← opening.zeros i1
  opening.Ring.coefficients_loop { start := 0#usize, «end» := opening.LIMBS }
    self v scale out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::residues]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.residues_loop.body
  (count : Std.Usize) (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← i * count
    let i2 ← i + 1#usize
    let i3 ← i2 * count
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) all
    let i4 ← opening.DEGREE
    let i5 ← i * i4
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let i8 ← i7 + count
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := i5, «end» := i8 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let v2 := index_mut_back s2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::residues]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.residues_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => opening.Ring.residues_loop.body count all iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::residues]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.residues
  (self : opening.Ring) (v : Slice Std.U32) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let a := Array.repeat 6#usize 1#u64
  let all ← opening.Ring.coefficients self v a
  let i ← opening.LIMBS * count
  let out ← opening.zeros i
  opening.Ring.residues_loop { start := 0#usize, «end» := opening.LIMBS } count
    all out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::mul]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.mul_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Array.index_usize self i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← opening.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.DEGREE
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i2, «end» := i5 }
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) a
        { start := i7 }
    let i8 ← opening.DEGREE
    let i9 ← i * i8
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) b
        { start := i9 }
    let s3 ← kernel.portable.Portable.mul l.whole s s1 s2
    let v1 := index_mut_back s3
    let out1 := deref_mut_back v1
    ok (cont (iter1, self, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::mul]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.mul_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice Std.U32) (b : Slice Std.U32)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, self1, out1) => opening.Ring.mul_loop.body a b iter1 self1
      out1)
    (iter, self, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::mul]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.mul
  (self : opening.Ring) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← opening.DEGREE
  let i1 ← opening.LIMBS * i
  let out ← opening.zeros i1
  opening.Ring.mul_loop { start := 0#usize, «end» := opening.LIMBS } self a b
    out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::add]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.add_loop.body
  (b : Slice Std.U32) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : opening.Ring) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring × (Slice
    Std.U32)) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let l ← Array.index_usize self i
    let i1 ← i * n
    let i2 ← i + 1#usize
    let i3 ← i2 * n
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) a
        { start := i1, «end» := i3 }
    let i4 ← i * n
    let i5 ← i + 1#usize
    let i6 ← i5 * n
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) b { start := i4, «end» := i6 }
    let s2 ← kernel.portable.Portable.add l.whole s s1
    let a1 := index_mut_back s2
    ok (cont (iter1, self, a1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::add]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice Std.U32) (b : Slice Std.U32) (n : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, self1, a1) => opening.Ring.add_loop.body b n iter1 self1 a1)
    (iter, self, a)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::add]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.add
  (self : opening.Ring) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let n ← i / opening.LIMBS
  opening.Ring.add_loop { start := 0#usize, «end» := opening.LIMBS } self a b n

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::subtract]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.subtract_loop.body
  (b : Slice Std.U32) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : opening.Ring) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring × (Slice
    Std.U32)) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let l ← Array.index_usize self i
    let i1 ← i * n
    let i2 ← i + 1#usize
    let i3 ← i2 * n
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) a
        { start := i1, «end» := i3 }
    let i4 ← i * n
    let i5 ← i + 1#usize
    let i6 ← i5 * n
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) b { start := i4, «end» := i6 }
    let s2 ← kernel.portable.Portable.sub l.whole s s1
    let a1 := index_mut_back s2
    ok (cont (iter1, self, a1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::subtract]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.subtract_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice Std.U32) (b : Slice Std.U32) (n : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, self1, a1) => opening.Ring.subtract_loop.body b n iter1 self1
      a1)
    (iter, self, a)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::subtract]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.subtract
  (self : opening.Ring) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let n ← i / opening.LIMBS
  opening.Ring.subtract_loop { start := 0#usize, «end» := opening.LIMBS } self
    a b n

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::scale]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.scale_loop.body
  (k : Array Std.U64 6#usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring × (Slice
    Std.U32)) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let l ← Array.index_usize self i
    let i1 ← i * n
    let i2 ← i + 1#usize
    let i3 ← i2 * n
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) a
        { start := i1, «end» := i3 }
    let i4 ← Array.index_usize k i
    let s1 ← kernel.portable.Portable.smul l.whole s i4
    let a1 := index_mut_back s1
    ok (cont (iter1, self, a1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::scale]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice Std.U32) (k : Array Std.U64 6#usize) (n : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, self1, a1) => opening.Ring.scale_loop.body k n iter1 self1 a1)
    (iter, self, a)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::scale]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.scale
  (self : opening.Ring) (a : Slice Std.U32) (k : Array Std.U64 6#usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len a
  let n ← i / opening.LIMBS
  opening.Ring.scale_loop { start := 0#usize, «end» := opening.LIMBS } self a k
    n

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::combine]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.combine_loop.body
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (k : Slice (Array Std.U64 6#usize)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Array.index_usize self i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← i * n
    let i2 ← i + 1#usize
    let i3 ← i2 * n
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let i4 ← i * n
    let v1 ← opening.column k i
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← kernel.portable.Portable.lincomb_at l.whole s a i4 s1
    let v2 := index_mut_back s2
    let out1 := deref_mut_back v2
    ok (cont (iter1, self, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::combine]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.combine_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (k : Slice (Array Std.U64 6#usize)) (n : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, self1, out1) => opening.Ring.combine_loop.body a k n iter1
      self1 out1)
    (iter, self, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::combine]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.combine
  (self : opening.Ring) (a : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  (k : Slice (Array Std.U64 6#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let z ← Slice.index_usize a 0#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let i := alloc.vec.Vec.len v
  let n ← i / opening.LIMBS
  let z1 ← Slice.index_usize a 0#usize
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let i1 := alloc.vec.Vec.len v1
  let out ← opening.zeros i1
  opening.Ring.combine_loop { start := 0#usize, «end» := opening.LIMBS } self a
    k n out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::fractions]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.fractions_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (scale : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring × (Array
    Std.U64 6#usize)) (opening.Ring × (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, scale))
  | some i =>
    let l ← Array.index_usize self i
    let a ← Array.update scale i l.crt
    ok (cont (iter1, self, a))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::fractions]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.fractions_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (scale : Array Std.U64 6#usize) :
  Result (opening.Ring × (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, self1, scale1) => opening.Ring.fractions_loop.body iter1 self1
      scale1)
    (iter, self, scale)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::fractions]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.fractions
  (self : opening.Ring) (v : Slice Std.U32) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  let scale := Array.repeat 6#usize 0#u64
  let (self1, scale1) ←
    opening.Ring.fractions_loop { start := 0#usize, «end» := opening.LIMBS }
      self scale
  let z ← opening.Ring.coefficients self1 v scale1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v1
  opening.sum_fractions s count

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::residue_fractions]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.residue_fractions_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (k : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring × (Array
    Std.U64 6#usize)) (opening.Ring × (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, k))
  | some i =>
    let l ← Array.index_usize self i
    let a ← Array.update k i l.crt
    ok (cont (iter1, self, a))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::residue_fractions]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.residue_fractions_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (k : Array Std.U64 6#usize) :
  Result (opening.Ring × (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, self1, k1) => opening.Ring.residue_fractions_loop.body iter1
      self1 k1)
    (iter, self, k)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::residue_fractions]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.residue_fractions
  (self : opening.Ring) (x : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 x
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let k := Array.repeat 6#usize 0#u64
  let (self1, k1) ←
    opening.Ring.residue_fractions_loop
      { start := 0#usize, «end» := opening.LIMBS } self k
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) y
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← opening.Ring.scale self1 s k1
  let v2 := deref_mut_back1 s1
  let y1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) y1
  let s2 := alloc.vec.Vec.deref v3
  let i := Slice.len x
  let i1 ← i / opening.LIMBS
  opening.sum_fractions s2 i1

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::scaled]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.scaled
  (self : opening.Ring) (num : Std.U64) (den : Std.U64) :
  Result (Array Std.U64 6#usize)
  := do
  opening.scaled num den

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::add_constant]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.add_constant_loop.body
  (x : Array Std.U64 6#usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize x i
    let l ← Array.index_usize self i
    let i2 ← kernel.portable.Portable.impl.r l.whole
    let i3 ← Array.index_usize opening.PRIMES i
    let i4 ← kernel.mulm i1 i2 i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← opening.DEGREE
    let unit ← alloc.vec.from_elem core.clone.CloneU32 i5 i6
    let l1 ← Array.index_usize self i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i7 ← i * n
    let i8 ← i + 1#usize
    let i9 ← i8 * n
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i7, «end» := i9 }
    let s1 := alloc.vec.Vec.deref unit
    let s2 ← kernel.portable.Portable.add l1.whole s s1
    let v1 := index_mut_back s2
    let z1 := deref_mut_back v1
    ok (cont (iter1, self, z1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::add_constant]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.add_constant_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (x : Array Std.U64 6#usize)
  (n : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, self1, z1) => opening.Ring.add_constant_loop.body x n iter1
      self1 z1)
    (iter, self, z)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::add_constant]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.add_constant
  (self : opening.Ring) (c : opening.Ciphertext) (num : Std.U64)
  (den : Std.U64) :
  Result opening.Ciphertext
  := do
  let x ← opening.scaled num den
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) c.c0
  let i := alloc.vec.Vec.len v
  let n ← i / opening.LIMBS
  let z ←
    opening.Ring.add_constant_loop { start := 0#usize, «end» := opening.LIMBS }
      self c.c0 x n
  ok { c with c0 := z }

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::times_x]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.times_x_loop.body
  (v : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some _ =>
    let s ← lift (Array.to_slice v)
    let rows1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI64 rows s
    ok (cont (iter1, rows1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::times_x]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.times_x_loop
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I64 256#usize)
  (rows : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, rows1) => opening.Ring.times_x_loop.body v iter1 rows1)
    (iter, rows)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::times_x]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.times_x
  (self : opening.Ring) (v : Array Std.I64 256#usize) (c : opening.Ciphertext)
  :
  Result opening.Ciphertext
  := do
  let i ← opening.DEGREE
  let rows := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 ← opening.DEGREE
  let i2 ← i1 / kernel.ROW
  let rows1 ←
    opening.Ring.times_x_loop { start := 0#usize, «end» := i2 } v rows
  let s := alloc.vec.Vec.deref rows1
  let x ← opening.Ring.from_integers self s
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) x
  let s1 := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) c.c0
  let s2 := alloc.vec.Vec.deref v2
  let z ← opening.Ring.mul self s1 s2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) x
  let s3 := alloc.vec.Vec.deref v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) c.c1
  let s4 := alloc.vec.Vec.deref v4
  let z1 ← opening.Ring.mul self s3 s4
  ok { c0 := z, c1 := z1 }

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::lock_coefficients]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.lock_coefficients_loop.body
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← opening.LOCK_KEY_LEN
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← opening.LOCK_KEY_LEN
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i2, «end» := i5 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) all
    let i6 ← opening.DEGREE
    let i7 ← i * i6
    let i8 ← i + 1#usize
    let i9 ← opening.DEGREE
    let i10 ← i8 * i9
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v1 { start := i7, «end» := i10 }
    let s2 ← opening.read_limb s s1
    let v2 := index_mut_back s2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::lock_coefficients]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.lock_coefficients_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => opening.Ring.lock_coefficients_loop.body all iter1
      out1)
    (iter, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::lock_coefficients]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.lock_coefficients
  (self : opening.Ring) (v : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let a := Array.repeat 6#usize 1#u64
  let all ← opening.Ring.coefficients self v a
  let i ← opening.LOCK_KEY_LEN
  let i1 ← opening.LIMBS * i
  let out ← opening.zeros i1
  opening.Ring.lock_coefficients_loop
    { start := 0#usize, «end» := opening.LIMBS } all out

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multipliers]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.multipliers_loop.body
  (a : Slice (alloc.vec.Vec (alloc.vec.Vec Std.I64))) (scale : Slice Std.U64)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let l ← Array.index_usize self i
    let i1 ← i * n
    let i2 ← i + 1#usize
    let i3 ← i2 * n
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i1, «end» := i3 }
    let s1 ← opening.Limb.multipliers l s a scale
    let values1 := index_mut_back s1
    ok (cont (iter1, self, values1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multipliers]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.multipliers_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (a : Slice (alloc.vec.Vec (alloc.vec.Vec Std.I64))) (scale : Slice Std.U64)
  (n : Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, self1, values1) => opening.Ring.multipliers_loop.body a scale
      n iter1 self1 values1)
    (iter, self, values)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multipliers]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.multipliers
  (self : opening.Ring) (a : Slice (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (scale : Slice Std.U64) :
  Result opening.Multipliers
  := do
  let rows := Slice.len a
  let columns := Slice.len scale
  let i ← rows * columns
  let n ← i * kernel.ROW
  let i1 ← opening.LIMBS * n
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let values1 ←
    opening.Ring.multipliers_loop { start := 0#usize, «end» := opening.LIMBS }
      self a scale n values
  ok { values := values1, rows, columns }

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multiply_columns]: loop body 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.multiply_columns_loop0.body
  (vectors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let l ← Array.index_usize self i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) x
    let i1 ← i * m
    let i2 ← i + 1#usize
    let i3 ← i2 * m
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let i4 ← opening.LOCK_KEY_LEN
    let i5 ← i * i4
    let s1 ← opening.Limb.columns l s vectors i5
    let v1 := index_mut_back s1
    let x1 := deref_mut_back v1
    ok (cont (iter1, self, x1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multiply_columns]: loop 0:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.multiply_columns_loop0
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (vectors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (m : Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (opening.Ring × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, self1, x1) => opening.Ring.multiply_columns_loop0.body vectors
      m iter1 self1 x1)
    (iter, self, x)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multiply_columns]: loop body 1:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.Ring.multiply_columns_loop1.body
  (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (m : Std.Usize) (n : Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × opening.Ring ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← n * i
    let i3 ← i1 * i2
    let values ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i3 }
    let l ← Array.index_usize self i1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i4 ← i1 * n
    let i5 ← i1 + 1#usize
    let i6 ← i5 * n
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v1 { start := i4, «end» := i6 }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) x
    let i7 ← i1 * m
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v2 { start := i7 }
    let s2 ← opening.Limb.multiply_rows l s values s1 i
    let v3 := index_mut_back s2
    let out1 := deref_mut_back v3
    ok (cont (iter1, self, out1))

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multiply_columns]: loop 1:
    Source: 'graupel/fhe/src/opening.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.Ring.multiply_columns_loop1
  (iter : core.ops.range.Range Std.Usize) (self : opening.Ring)
  (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (m : Std.Usize) (n : Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, self1, out1) => opening.Ring.multiply_columns_loop1.body v i m
      n x iter1 self1 out1)
    (iter, self, out)

/-- [graupel_fhe::opening::{graupel_fhe::opening::Ring}::multiply_columns]:
    Source: 'graupel/fhe/src/opening.rs' -/
def _root_.graupel_fhe.opening.Ring.multiply_columns
  (self : opening.Ring) (a : opening.Multipliers)
  (vectors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  let m ← a.columns * kernel.ROW
  let n ← a.rows * kernel.ROW
  let i ← opening.LIMBS * m
  let x ← opening.zeros i
  let i1 ← opening.LIMBS * n
  let out ← opening.zeros i1
  let (self1, x1) ←
    opening.Ring.multiply_columns_loop0
      { start := 0#usize, «end» := opening.LIMBS } self vectors m x
  let out1 ←
    opening.Ring.multiply_columns_loop1
      { start := 0#usize, «end» := opening.LIMBS } self1 a.values a.columns m n
      x1 out
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out1
  let s := alloc.vec.Vec.deref v
  opening.sum_fractions s n

end graupel_fhe
