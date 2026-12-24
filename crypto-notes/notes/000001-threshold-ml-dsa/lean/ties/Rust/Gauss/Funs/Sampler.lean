-- Written by code/translate.sh from the crate gauss. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gauss.Types
import Rust.Gauss.Models
import Rust.Gauss.Funs.Width
import Rust.Gauss.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gauss

variable [X : Ext]

/-- [gauss::sampler::store]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.store_loop.body
  (a : Array Std.U64 64#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← 1#i32 <<< 23#i32
    let i4 ← lift (core.num.I32.wrapping_sub i2 i3)
    let i5 ← 64#usize * l
    let i6 ← i5 + i
    let a1 ← Array.update out i6 i4
    ok (cont (iter1, a1))

/-- [gauss::sampler::store]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.store_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize)
  (l : Std.Usize) (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => sampler.store_loop.body a l iter1 out1)
    (iter, out)

/-- [gauss::sampler::store]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.store
  (a : Array Std.U64 64#usize) (l : Std.Usize) (out : Array Std.I32 256#usize)
  :
  Result (Array Std.I32 256#usize)
  := do
  sampler.store_loop { start := 0#usize, «end» := 64#usize } a l out

/-- [gauss::sampler::column]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.column_loop0.body
  (y : Array (Array Std.U64 4#usize) 24#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some b =>
    let a1 ← Array.index_usize y b
    let i ← Array.index_usize a1 l
    let a2 ← Array.update a b i
    ok (cont (iter1, a2))

/-- [gauss::sampler::column]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.column_loop0
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) (l : Std.Usize)
  (a : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, a1) => sampler.column_loop0.body y l iter1 a1)
    (iter, a)

/-- [gauss::sampler::column]: loop body 1:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.column_loop1.body
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some b => let a1 ← Array.update a b 0#u64
              ok (cont (iter1, a1))

/-- [gauss::sampler::column]: loop 1:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.column_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, a1) => sampler.column_loop1.body iter1 a1)
    (iter, a)

/-- [gauss::sampler::column]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.column
  (y : Array (Array Std.U64 4#usize) 24#usize) (l : Std.Usize)
  (a : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  let a1 ← sampler.column_loop0 { start := 0#usize, «end» := 24#usize } y l a
  sampler.column_loop1 { start := 24#usize, «end» := 64#usize } a1

/-- [gauss::sampler::exchange]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.exchange_loop.body
  (j : Std.Usize) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some q =>
    let i ← q / j
    let i1 ← i * j
    let k ← q + i1
    let i2 ← Array.index_usize a k
    let i3 ← i2 >>> j
    let i4 ← k + j
    let i5 ← Array.index_usize a i4
    let i6 ← lift (i3 ^^^ i5)
    let t ← lift (i6 &&& mask)
    let i7 ← t <<< j
    let i8 ← Array.index_usize a k
    let i9 ← lift (i8 ^^^ i7)
    let a1 ← Array.update a k i9
    let i10 ← k + j
    let i11 ← Array.index_usize a1 i10
    let i12 ← lift (i11 ^^^ t)
    let a2 ← Array.update a1 i10 i12
    ok (cont (iter1, a2))

/-- [gauss::sampler::exchange]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.exchange_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize)
  (j : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, a1) => sampler.exchange_loop.body j mask iter1 a1)
    (iter, a)

/-- [gauss::sampler::exchange]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.exchange
  (a : Array Std.U64 64#usize) (j : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 64#usize)
  := do
  sampler.exchange_loop { start := 0#usize, «end» := 32#usize } a j mask

/-- [gauss::sampler::transpose]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.transpose
  (a : Array Std.U64 64#usize) : Result (Array Std.U64 64#usize) := do
  let a1 ← sampler.exchange a 32#usize 4294967295#u64
  let a2 ← sampler.exchange a1 16#usize 281470681808895#u64
  let a3 ← sampler.exchange a2 8#usize 71777214294589695#u64
  let a4 ← sampler.exchange a3 4#usize 1085102592571150095#u64
  let a5 ← sampler.exchange a4 2#usize 3689348814741910323#u64
  sampler.exchange a5 1#usize 6148914691236517205#u64

/-- [gauss::sampler::write]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.write_loop.body
  (y : Array (Array Std.U64 4#usize) 24#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 256#usize)
  (a : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize) × (Array Std.U64 64#usize)) ((Array Std.I32 256#usize) × (Array
    Std.U64 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, a))
  | some l =>
    let a1 ← sampler.column y l a
    let a2 ← sampler.transpose a1
    let out1 ← sampler.store a2 l out
    ok (cont (iter1, out1, a2))

/-- [gauss::sampler::write]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.write_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) (out : Array Std.I32 256#usize)
  (a : Array Std.U64 64#usize) :
  Result ((Array Std.I32 256#usize) × (Array Std.U64 64#usize))
  := do
  loop
    (fun (iter1, out1, a1) => sampler.write_loop.body y iter1 out1 a1)
    (iter, out, a)

/-- [gauss::sampler::write]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.write
  (y : Array (Array Std.U64 4#usize) 24#usize) (out : Array Std.I32 256#usize)
  :
  Result (Array Std.I32 256#usize)
  := do
  let a := Array.repeat 64#usize 0#u64
  let (out1, a1) ←
    sampler.write_loop { start := 0#usize, «end» := 4#usize } y out a
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) a1
  ok out1

/-- [gauss::sampler::ONES]
    Source: 'common/gauss/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.gauss.sampler.ONES : Array Std.U64 4#usize :=
  Array.repeat 4#usize core.num.U64.MAX

/-- [gauss::sampler::ZERO]
    Source: 'common/gauss/src/sampler.rs' -/
@[global_simps, irreducible]
def _root_.gauss.sampler.ZERO : Array Std.U64 4#usize := Array.repeat 4#usize 0#u64

/-- [gauss::sampler::constant]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.constant_loop.body
  (v : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U64 4#usize) 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 24#usize)) (Array (Array Std.U64 4#usize) 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← v >>> b
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then let a ← Array.update x b sampler.ONES
         ok (cont (iter1, a))
    else ok (cont (iter1, x))

/-- [gauss::sampler::constant]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.constant_loop
  (iter : core.ops.range.Range Std.Usize) (v : Std.U32)
  (x : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  loop
    (fun (iter1, x1) => sampler.constant_loop.body v iter1 x1)
    (iter, x)

/-- [gauss::sampler::constant]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.constant
  (v : Std.U32) : Result (Array (Array Std.U64 4#usize) 24#usize) := do
  let x := Array.repeat 24#usize sampler.ZERO
  sampler.constant_loop { start := 0#usize, «end» := 24#usize } v x

/-- [gauss::sampler::and]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.and
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i &&& i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 &&& i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 &&& i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 &&& i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [gauss::sampler::xor]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.xor
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [gauss::sampler::bump]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.bump
  (n : Array (Array Std.U64 4#usize) 4#usize) (x : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  let a ← Array.index_usize n 0#usize
  let c1 ← sampler.and a x
  let a1 ← Array.index_usize n 1#usize
  let c2 ← sampler.and a1 c1
  let a2 ← Array.index_usize n 2#usize
  let c3 ← sampler.and a2 c2
  let a3 ← Array.index_usize n 0#usize
  let a4 ← sampler.xor a3 x
  let a5 ← Array.index_usize n 1#usize
  let a6 ← sampler.xor a5 c1
  let a7 ← Array.index_usize n 2#usize
  let a8 ← sampler.xor a7 c2
  let a9 ← Array.index_usize n 3#usize
  let a10 ← sampler.xor a9 c3
  ok (Array.make 4#usize [ a4, a6, a8, a10 ])

/-- [gauss::sampler::read]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.read
  (planes : Array Std.U64 7616#usize) (p : Std.Usize) (step : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize planes p
  let i1 ← p + step
  let i2 ← Array.index_usize planes i1
  let i3 ← 2#usize * step
  let i4 ← p + i3
  let i5 ← Array.index_usize planes i4
  let i6 ← 3#usize * step
  let i7 ← p + i6
  let i8 ← Array.index_usize planes i7
  ok (Array.make 4#usize [ i, i2, i5, i8 ])

/-- [gauss::sampler::ones]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.ones_loop.body
  (planes : Array Std.U64 7616#usize) (p : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (n : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some r =>
    let i ← step * r
    let i1 ← p + i
    let a ← sampler.read planes i1 1#usize
    let n1 ← sampler.bump n a
    ok (cont (iter1, n1))

/-- [gauss::sampler::ones]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.ones_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (p : Std.Usize) (step : Std.Usize)
  (n : Array (Array Std.U64 4#usize) 4#usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, n1) => sampler.ones_loop.body planes p step iter1 n1)
    (iter, n)

/-- [gauss::sampler::ones]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.ones
  (planes : Array Std.U64 7616#usize) (p : Std.Usize) (step : Std.Usize)
  (m : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  let n := Array.repeat 4#usize sampler.ZERO
  sampler.ones_loop { start := 0#usize, «end» := m } planes p step n

/-- [gauss::sampler::or]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.or
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ||| i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ||| i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ||| i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [gauss::sampler::add]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.add_loop.body
  (x : Array (Array Std.U64 4#usize) 24#usize)
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) (carry : Array Std.U64 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 24#usize) × (Array Std.U64 4#usize)) (Array (Array Std.U64
    4#usize) 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some b =>
    let p ← Array.index_usize y b
    let q ← Array.index_usize x b
    let s ← sampler.xor p q
    let a ← sampler.xor s carry
    let a1 ← Array.update y b a
    let a2 ← sampler.and p q
    let a3 ← sampler.and s carry
    let carry1 ← sampler.or a2 a3
    ok (cont (iter1, a1, carry1))

/-- [gauss::sampler::add]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize)
  (x : Array (Array Std.U64 4#usize) 24#usize) (carry : Array Std.U64 4#usize)
  :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  loop
    (fun (iter1, y1, carry1) => sampler.add_loop.body x iter1 y1 carry1)
    (iter, y, carry)

/-- [gauss::sampler::add]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.add
  (y : Array (Array Std.U64 4#usize) 24#usize)
  (x : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  sampler.add_loop { start := 0#usize, «end» := 24#usize } y x sampler.ZERO

/-- [gauss::sampler::climb]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.climb_loop.body
  (planes : Array Std.U64 7616#usize) (a : Array Std.U8 12#usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize) (p : Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Array
    (Array Std.U64 4#usize) 24#usize)) (Array (Array Std.U64 4#usize)
    24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some l =>
    let i ← Array.index_usize a l
    let m ← lift (core.convert.num.FromUsizeU8.from i)
    let n ← sampler.ones planes p step m
    let x := Array.repeat 24#usize sampler.ZERO
    let a1 ← Array.index_usize n 0#usize
    let x1 ← Array.update x l a1
    let a2 ← Array.index_usize n 1#usize
    let i1 ← l + 1#usize
    let x2 ← Array.update x1 i1 a2
    let a3 ← Array.index_usize n 2#usize
    let i2 ← l + 2#usize
    let x3 ← Array.update x2 i2 a3
    let a4 ← Array.index_usize n 3#usize
    let i3 ← l + 3#usize
    let x4 ← Array.update x3 i3 a4
    let y1 ← sampler.add y x4
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) n
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x4
    let i4 ← step * m
    let p1 ← p + i4
    ok (cont (iter1, p1, y1))

/-- [gauss::sampler::climb]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.climb_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (a : Array Std.U8 12#usize) (p : Std.Usize) (step : Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  loop
    (fun (iter1, p1, y1) => sampler.climb_loop.body planes a step iter1 p1 y1)
    (iter, p, y)

/-- [gauss::sampler::climb]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.climb
  (planes : Array Std.U64 7616#usize) (w : width.Width) (p : Std.Usize)
  (step : Std.Usize) (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  sampler.climb_loop { start := 0#usize, «end» := w.levels } planes w.ladder p
    step y

/-- [gauss::sampler::not]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.not
  (a : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (~~~ i)
  let i2 ← Array.index_usize a 1#usize
  let i3 ← lift (~~~ i2)
  let i4 ← Array.index_usize a 2#usize
  let i5 ← lift (~~~ i4)
  let i6 ← Array.index_usize a 3#usize
  let i7 ← lift (~~~ i6)
  ok (Array.make 4#usize [ i1, i3, i5, i7 ])

/-- [gauss::sampler::magnitude]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.magnitude_loop0.body
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (below : Array Std.U64 4#usize) (sign : Array Std.U64 4#usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 24#usize)) (Array (Array Std.U64 4#usize) 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some b =>
    let i ← lanes * b
    let i1 ← i + g
    let index ← sampler.read planes i1 1#usize
    let a ← sampler.not below
    let i2 ← 96#usize + b
    let a1 ← Array.index_usize entry i2
    let a2 ← sampler.xor index a1
    let a3 ← sampler.and a a2
    let mag ← sampler.xor index a3
    let a4 ← sampler.xor mag sign
    let i3 ← j + b
    let a5 ← Array.update y i3 a4
    ok (cont (iter1, a5))

/-- [gauss::sampler::magnitude]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.magnitude_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (below : Array Std.U64 4#usize) (sign : Array Std.U64 4#usize)
  (j : Std.Usize) (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  loop
    (fun (iter1, y1) => sampler.magnitude_loop0.body planes lanes g entry below
      sign j iter1 y1)
    (iter, y)

/-- [gauss::sampler::magnitude]: loop body 1:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.magnitude_loop1.body
  (sign : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 24#usize)) (Array (Array Std.U64 4#usize) 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some b => let a ← Array.update y b sign
              ok (cont (iter1, a))

/-- [gauss::sampler::magnitude]: loop 1:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.magnitude_loop1
  (iter : core.ops.range.Range Std.Usize) (sign : Array Std.U64 4#usize)
  (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  loop
    (fun (iter1, y1) => sampler.magnitude_loop1.body sign iter1 y1)
    (iter, y)

/-- [gauss::sampler::magnitude]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.magnitude
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (below : Array Std.U64 4#usize) (sign : Array Std.U64 4#usize)
  (j : Std.Usize) (y : Array (Array Std.U64 4#usize) 24#usize) :
  Result (Array (Array Std.U64 4#usize) 24#usize)
  := do
  let y1 ←
    sampler.magnitude_loop0 { start := 0#usize, «end» := 8#usize } planes lanes
      g entry below sign j y
  let i ← j + 8#usize
  sampler.magnitude_loop1 { start := i, «end» := 24#usize } sign y1

/-- [gauss::sampler::{gauss::sampler::Ties}::count]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.Ties.count
  (self : sampler.Ties) (tie : Std.U64) : Result sampler.Ties := do
  let carry ← lift (self.low &&& tie)
  let i ← lift (self.low ^^^ tie)
  let i1 ← lift (self.high &&& carry)
  let i2 ← lift (self.four ||| i1)
  let i3 ← lift (self.high ^^^ carry)
  ok { low := i, high := i3, four := i2 }

/-- [gauss::sampler::borrow]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.borrow
  (u : Array Std.U64 4#usize) (v : Array Std.U64 4#usize)
  (below : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let a ← sampler.not u
  let a1 ← sampler.and a v
  let a2 ← sampler.xor u v
  let a3 ← sampler.not a2
  let a4 ← sampler.and a3 below
  sampler.or a1 a4

/-- [gauss::sampler::compare_high]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.compare_high_loop.body
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 4#usize)
  (tie : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (Array Std.U64 4#usize)) ((Array Std.U64 4#usize) × (Array
    Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, tie))
  | some t =>
    let i ← 9#usize + t
    let i1 ← lanes * i
    let i2 ← i1 + g
    let u ← sampler.read planes i2 1#usize
    let i3 ← 60#usize + t
    let a ← Array.index_usize entry i3
    let below1 ← sampler.borrow u a below
    let i4 ← 60#usize + t
    let a1 ← Array.index_usize entry i4
    let a2 ← sampler.xor u a1
    let a3 ← sampler.not a2
    let tie1 ← sampler.and tie a3
    ok (cont (iter1, below1, tie1))

/-- [gauss::sampler::compare_high]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.compare_high_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (below : Array Std.U64 4#usize) (tie : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, below1, tie1) => sampler.compare_high_loop.body planes lanes g
      entry iter1 below1 tie1)
    (iter, below, tie)

/-- [gauss::sampler::compare_high]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.compare_high
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (below : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  sampler.compare_high_loop { start := 0#usize, «end» := 36#usize } planes
    lanes g entry below sampler.ONES

/-- [gauss::sampler::compare_low]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.compare_low_loop.body
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some t =>
    let i ← 45#usize * lanes
    let i1 ← i + 60#usize
    let i2 ← i1 + g
    let i3 ← i2 + t
    let a ← sampler.read planes i3 1#usize
    let i4 ← 46#usize * lanes
    let i5 ← i4 + 119#usize
    let i6 ← 2#usize * g
    let i7 ← i5 + i6
    let i8 ← i7 + t
    let a1 ← sampler.read planes i8 2#usize
    let pools ← sampler.xor a a1
    let i9 ← 45#usize * lanes
    let i10 ← i9 + t
    let a2 ← sampler.read planes i10 0#usize
    let a3 ← sampler.xor a2 pools
    let a4 ← Array.index_usize entry t
    let below1 ← sampler.borrow a3 a4 below
    ok (cont (iter1, below1))

/-- [gauss::sampler::compare_low]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.compare_low_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize)
  (below : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, below1) => sampler.compare_low_loop.body planes lanes g entry
      iter1 below1)
    (iter, below)

/-- [gauss::sampler::compare_low]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.compare_low
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize) :
  Result (Array Std.U64 4#usize)
  := do
  sampler.compare_low_loop { start := 0#usize, «end» := 60#usize } planes lanes
    g entry sampler.ZERO

/-- [gauss::sampler::pick_eight]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.pick_eight_loop.body
  (sets : Slice (Array (Array Std.U64 4#usize) 16#usize)) (row : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← Slice.index_usize row k
    let i1 ← i % 16#u8
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let a ← Slice.index_usize sets k
    let a1 ← Array.index_usize a i2
    let x1 ← sampler.xor x a1
    ok (cont (iter1, x1))

/-- [gauss::sampler::pick_eight]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.pick_eight_loop
  (iter : core.ops.range.Range Std.Usize)
  (sets : Slice (Array (Array Std.U64 4#usize) 16#usize)) (row : Slice Std.U8)
  (x : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, x1) => sampler.pick_eight_loop.body sets row iter1 x1)
    (iter, x)

/-- [gauss::sampler::pick_eight]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.pick_eight
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (row : Array Std.U8 64#usize) («from» : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← «from» + 8#usize
  let sets1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice (Array (Array Std.U64
      4#usize) 16#usize))) sets { start := «from», «end» := i }
  let i1 ← «from» + 8#usize
  let row1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) row
      { start := «from», «end» := i1 }
  sampler.pick_eight_loop { start := 0#usize, «end» := 8#usize } sets1 row1
    sampler.ZERO

/-- [gauss::sampler::pick]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.pick_loop.body
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (row : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some q =>
    let i ← core.hint.black_box q
    let i1 ← i % 8#usize
    let i2 ← 8#usize * i1
    let a ← sampler.pick_eight sets row i2
    let x1 ← sampler.xor x a
    ok (cont (iter1, x1))

/-- [gauss::sampler::pick]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.pick_loop
  (iter : core.ops.range.Range Std.Usize)
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (row : Array Std.U8 64#usize) (x : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, x1) => sampler.pick_loop.body sets row iter1 x1)
    (iter, x)

/-- [gauss::sampler::pick]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.pick
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (row : Array Std.U8 64#usize) :
  Result (Array Std.U64 4#usize)
  := do
  sampler.pick_loop { start := 0#usize, «end» := 8#usize } sets row
    sampler.ZERO

/-- [gauss::sampler::look_up]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.look_up_loop.body
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (w : width.Width) (iter : core.ops.range.Range Std.Usize)
  (entry : Array (Array Std.U64 4#usize) 104#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 104#usize)) (Array (Array Std.U64 4#usize) 104#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some b =>
    let a ← Array.index_usize w.pattern b
    let a1 ← sampler.pick sets a
    let a2 ← Array.update entry b a1
    ok (cont (iter1, a2))

/-- [gauss::sampler::look_up]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.look_up_loop
  (iter : core.ops.range.Range Std.Usize)
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (w : width.Width) (entry : Array (Array Std.U64 4#usize) 104#usize) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  loop
    (fun (iter1, entry1) => sampler.look_up_loop.body sets w iter1 entry1)
    (iter, entry)

/-- [gauss::sampler::look_up]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.look_up
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  (w : width.Width) (entry : Array (Array Std.U64 4#usize) 104#usize) :
  Result (Array (Array Std.U64 4#usize) 104#usize)
  := do
  sampler.look_up_loop { start := 0#usize, «end» := width.ENTRY_BITS } sets w
    entry

/-- [gauss::sampler::unions]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.unions
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize)
  (c : Array Std.U64 4#usize) (d : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 16#usize)
  := do
  let ab ← sampler.or a b
  let cd ← sampler.or c d
  let a1 ← sampler.or a c
  let a2 ← sampler.or b c
  let a3 ← sampler.or ab c
  let a4 ← sampler.or a d
  let a5 ← sampler.or b d
  let a6 ← sampler.or ab d
  let a7 ← sampler.or a cd
  let a8 ← sampler.or b cd
  let a9 ← sampler.or ab cd
  ok
    (Array.make 16#usize [
      sampler.ZERO, a, b, ab, c, a1, a2, a3, d, a4, a5, a6, cd, a7, a8, a9
      ])

/-- [gauss::sampler::join]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.join_loop.body
  (cells : Array (Array Std.U64 4#usize) 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U64 4#usize) 16#usize) 64#usize)) (Array (Array (Array Std.U64 4#usize)
    16#usize) 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some k =>
    let i ← 4#usize * k
    let a ← Array.index_usize cells i
    let i1 ← 4#usize * k
    let i2 ← i1 + 1#usize
    let a1 ← Array.index_usize cells i2
    let i3 ← 4#usize * k
    let i4 ← i3 + 2#usize
    let a2 ← Array.index_usize cells i4
    let i5 ← 4#usize * k
    let i6 ← i5 + 3#usize
    let a3 ← Array.index_usize cells i6
    let a4 ← sampler.unions a a1 a2 a3
    let a5 ← Array.update sets k a4
    ok (cont (iter1, a5))

/-- [gauss::sampler::join]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.join_loop
  (iter : core.ops.range.Range Std.Usize)
  (cells : Array (Array Std.U64 4#usize) 256#usize)
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize) :
  Result (Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  := do
  loop
    (fun (iter1, sets1) => sampler.join_loop.body cells iter1 sets1)
    (iter, sets)

/-- [gauss::sampler::join]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.join
  (cells : Array (Array Std.U64 4#usize) 256#usize)
  (sets : Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize) :
  Result (Array (Array (Array Std.U64 4#usize) 16#usize) 64#usize)
  := do
  sampler.join_loop { start := 0#usize, «end» := 64#usize } cells sets

/-- [gauss::sampler::split]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.split_loop.body
  (n : Std.Usize) (x : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (cells : Array (Array Std.U64 4#usize) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 256#usize)) (Array (Array Std.U64 4#usize) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some c =>
    let a ← Array.index_usize cells c
    let a1 ← sampler.and a x
    let i ← c + n
    let cells1 ← Array.update cells i a1
    let a2 ← Array.index_usize cells1 c
    let a3 ← sampler.not x
    let a4 ← sampler.and a2 a3
    let a5 ← Array.update cells1 c a4
    ok (cont (iter1, a5))

/-- [gauss::sampler::split]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.split_loop
  (iter : core.ops.range.Range Std.Usize)
  (cells : Array (Array Std.U64 4#usize) 256#usize) (n : Std.Usize)
  (x : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 256#usize)
  := do
  loop
    (fun (iter1, cells1) => sampler.split_loop.body n x iter1 cells1)
    (iter, cells)

/-- [gauss::sampler::split]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.split
  (cells : Array (Array Std.U64 4#usize) 256#usize) (n : Std.Usize)
  (x : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 256#usize)
  := do
  sampler.split_loop { start := 0#usize, «end» := n } cells n x

/-- [gauss::sampler::find]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.find_loop.body
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cells : Array (Array Std.U64 4#usize) 256#usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 256#usize) × Std.Usize) (Array (Array Std.U64 4#usize) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some t =>
    let i ← lanes * t
    let i1 ← i + g
    let a ← sampler.read planes i1 1#usize
    let cells1 ← sampler.split cells n a
    let n1 ← n * 2#usize
    ok (cont (iter1, cells1, n1))

/-- [gauss::sampler::find]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.find_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (lanes : Std.Usize) (g : Std.Usize)
  (cells : Array (Array Std.U64 4#usize) 256#usize) (n : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 256#usize)
  := do
  loop
    (fun (iter1, cells1, n1) => sampler.find_loop.body planes lanes g iter1
      cells1 n1)
    (iter, cells, n)

/-- [gauss::sampler::find]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.find
  (planes : Array Std.U64 7616#usize) (lanes : Std.Usize) (g : Std.Usize)
  (cells : Array (Array Std.U64 4#usize) 256#usize) :
  Result (Array (Array Std.U64 4#usize) 256#usize)
  := do
  let a ← Array.update cells 0#usize sampler.ONES
  sampler.find_loop { start := 0#usize, «end» := 8#usize } planes lanes g a
    1#usize

/-- [gauss::sampler::four_lanes]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.four_lanes
  (work : sampler.Work) (w : width.Width) (lanes : Std.Usize) (g : Std.Usize)
  (p : Std.Usize) (step : Std.Usize) (out : Array Std.I32 256#usize) :
  Result (sampler.Work × (Array Std.I32 256#usize))
  := do
  let a ← sampler.find work.planes lanes g work.cells
  let a1 ← sampler.join a work.sets
  let a2 ← sampler.look_up a1 w work.entry
  let low ← sampler.compare_low work.planes lanes g a2
  let (below, tie) ← sampler.compare_high work.planes lanes g a2 low
  let i ← Array.index_usize tie 0#usize
  let t ← sampler.Ties.count work.ties i
  let i1 ← Array.index_usize tie 1#usize
  let t1 ← sampler.Ties.count t i1
  let i2 ← Array.index_usize tie 2#usize
  let t2 ← sampler.Ties.count t1 i2
  let i3 ← Array.index_usize tie 3#usize
  let t3 ← sampler.Ties.count t2 i3
  let i4 ← 8#usize * lanes
  let i5 ← i4 + g
  let sign ← sampler.read work.planes i5 1#usize
  let y := Array.repeat 24#usize sampler.ZERO
  let y1 ← sampler.magnitude work.planes lanes g a2 below sign w.levels y
  let x := Array.repeat 24#usize sampler.ZERO
  let x1 ← Array.update x w.levels sign
  let x2 ← sampler.climb work.planes w p step x1
  let y2 ← sampler.add y1 x2
  let a3 ← sampler.constant w.offset
  let y3 ← sampler.add y2 a3
  let out1 ← sampler.write y3 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) y3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x2
  ok ({ work with cells := a, sets := a1, entry := a2, ties := t3 }, out1)

/-- [gauss::sampler::part]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.part_loop.body
  (w : width.Width) (lanes : Std.Usize) (g : Std.Usize) (p : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (work : sampler.Work) (out : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sampler.Work × (Slice
    (Array Std.I32 256#usize))) (sampler.Work × (Slice (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (work, out))
  | some k =>
    let i ← 4#usize * k
    let i1 ← g + i
    let i2 ← 4#usize * k
    let i3 ← p + i2
    let (a, index_mut_back) ← Slice.index_mut_usize out k
    let (work1, a1) ← sampler.four_lanes work w lanes i1 i3 step a
    let s := index_mut_back a1
    ok (cont (iter1, work1, s))

/-- [gauss::sampler::part]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.part_loop
  (iter : core.ops.range.Range Std.Usize) (work : sampler.Work)
  (w : width.Width) (lanes : Std.Usize) (g : Std.Usize) (p : Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) (step : Std.Usize) :
  Result (sampler.Work × (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, work1, out1) => sampler.part_loop.body w lanes g p step iter1
      work1 out1)
    (iter, work, out)

/-- [gauss::sampler::part]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.part
  (work : sampler.Work) (w : width.Width) (lanes : Std.Usize) (g : Std.Usize)
  (p : Std.Usize) (out : Slice (Array Std.I32 256#usize)) :
  Result (sampler.Work × (Slice (Array Std.I32 256#usize)))
  := do
  let i := Slice.len out
  let step ← 4#usize * i
  let i1 := Slice.len out
  sampler.part_loop { start := 0#usize, «end» := i1 } work w lanes g p out step

/-- [gauss::sampler::put]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.put_loop.body
  (a : Array Std.U64 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    7616#usize)) (Array Std.U64 7616#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← 64#usize * k
    let i2 ← i1 + j
    let a1 ← Array.update planes i2 i
    ok (cont (iter1, a1))

/-- [gauss::sampler::put]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.put_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize)
  (k : Std.Usize) (planes : Array Std.U64 7616#usize) :
  Result (Array Std.U64 7616#usize)
  := do
  loop
    (fun (iter1, planes1) => sampler.put_loop.body a k iter1 planes1)
    (iter, planes)

/-- [gauss::sampler::put]:
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.put
  (a : Array Std.U64 64#usize) (k : Std.Usize)
  (planes : Array Std.U64 7616#usize) :
  Result (Array Std.U64 7616#usize)
  := do
  sampler.put_loop { start := 0#usize, «end» := 64#usize } a k planes

/-- [gauss::sampler::word]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.word
  (b : Array Std.U8 136#usize) («at» : Std.Usize) : Result Std.U64 := do
  let i ← Array.index_usize b «at»
  let i1 ← «at» + 1#usize
  let i2 ← Array.index_usize b i1
  let i3 ← «at» + 2#usize
  let i4 ← Array.index_usize b i3
  let i5 ← «at» + 3#usize
  let i6 ← Array.index_usize b i5
  let i7 ← «at» + 4#usize
  let i8 ← Array.index_usize b i7
  let i9 ← «at» + 5#usize
  let i10 ← Array.index_usize b i9
  let i11 ← «at» + 6#usize
  let i12 ← Array.index_usize b i11
  let i13 ← «at» + 7#usize
  let i14 ← Array.index_usize b i13
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i, i2, i4, i6, i8, i10, i12, i14 ]))

/-- [gauss::sampler::words]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.words_loop.body
  (blocks : Slice (Array Std.U8 136#usize)) (per : Std.Usize)
  (block : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← per * i
    let i2 ← i1 + block
    let a1 ← Slice.index_usize blocks i2
    let i3 ← sampler.word a1 «at»
    let a2 ← Array.update a i i3
    ok (cont (iter1, a2))

/-- [gauss::sampler::words]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.words_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (per : Std.Usize)
  (a : Array Std.U64 64#usize) (block : Std.Usize) («at» : Std.Usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, a1) => sampler.words_loop.body blocks per block «at» iter1 a1)
    (iter, a)

/-- [gauss::sampler::words]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.words
  (blocks : Slice (Array Std.U8 136#usize)) (per : Std.Usize) (k : Std.Usize)
  (a : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  let block ← k / 17#usize
  let i ← k % 17#usize
  let «at» ← 8#usize * i
  sampler.words_loop { start := 0#usize, «end» := 64#usize } blocks per a block
    «at»

/-- [gauss::sampler::lay]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.lay_loop.body
  (blocks : Slice (Array Std.U8 136#usize)) (per : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 7616#usize)
  (a : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    7616#usize) × (Array Std.U64 64#usize)) ((Array Std.U64 7616#usize) ×
    (Array Std.U64 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (planes, a))
  | some k =>
    let a1 ← sampler.words blocks per k a
    let a2 ← sampler.transpose a1
    let planes1 ← sampler.put a2 k planes
    ok (cont (iter1, planes1, a2))

/-- [gauss::sampler::lay]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.lay_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (per : Std.Usize)
  (planes : Array Std.U64 7616#usize) (a : Array Std.U64 64#usize) :
  Result ((Array Std.U64 7616#usize) × (Array Std.U64 64#usize))
  := do
  loop
    (fun (iter1, planes1, a1) => sampler.lay_loop.body blocks per iter1 planes1
      a1)
    (iter, planes, a)

/-- [gauss::sampler::lay]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.lay
  (blocks : Slice (Array Std.U8 136#usize)) (per : Std.Usize)
  (planes : Array Std.U64 7616#usize) :
  Result (Array Std.U64 7616#usize)
  := do
  let a := Array.repeat 64#usize 0#u64
  let i ← 17#usize * per
  let (planes1, a1) ←
    sampler.lay_loop { start := 0#usize, «end» := i } blocks per planes a
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) a1
  ok planes1

/-- [gauss::sampler::{impl core::ops::drop::Drop for gauss::sampler::Work}::drop]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.Work.Insts.CoreOpsDropDrop.drop
  (self : sampler.Work) : Result sampler.Work := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.planes
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.cells
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) self.sets
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.entry
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes
      self.ties.low
  let i1 ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes
      self.ties.high
  let i2 ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes
      self.ties.four
  let a4 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.fill
  ok
    {
      planes := a,
      cells := a1,
      sets := a2,
      entry := a3,
      ties := { low := i, high := i1, four := i2 },
      fill := a4
    }

/-- [gauss::sampler::sample]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.sample
  (w1 : width.Width) (w2 : width.Width)
  (blocks : Slice (Array Std.U8 136#usize))
  (one : Slice (Array Std.I32 256#usize))
  (two : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)) × (Slice (Array Std.I32
    256#usize)))
  := do
  let i := Slice.len one
  let i1 := Slice.len two
  let i2 ← i + i1
  let lanes ← 4#usize * i2
  let i3 ← 48#usize * lanes
  let first ← i3 + 177#usize
  let a := Array.repeat 7616#usize 0#u64
  let a1 := Array.repeat 256#usize sampler.ZERO
  let a2 := Array.repeat 16#usize sampler.ZERO
  let a3 := Array.repeat 64#usize a2
  let a4 := Array.repeat 104#usize sampler.ZERO
  let a5 := Array.repeat 5#usize 0#u64
  let i4 ← lanes / 8#usize
  let a6 ← sampler.lay blocks i4 a
  let (work, one1) ←
    sampler.part
      {
        planes := a6,
        cells := a1,
        sets := a3,
        entry := a4,
        ties := { low := 0#u64, high := 0#u64, four := 0#u64 },
        fill := a5
      } w1 lanes 0#usize first one
  let i5 := Slice.len one1
  let i6 ← 4#usize * i5
  let i7 := Slice.len one1
  let i8 ← 4#usize * i7
  let i9 ← i8 * w1.bits
  let i10 ← first + i9
  let (work1, two1) ← sampler.part work w2 lanes i6 i10 two
  ok (work1.ties.four != 0#u64, one1, two1)

/-- [gauss::sampler::PLANES]
    Source: 'common/gauss/src/sampler.rs' -/
@[global_simps, irreducible] def _root_.gauss.sampler.PLANES : Std.Usize := 7616#usize

/-- [gauss::sampler::sample_planes]: loop body 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop_body]
def _root_.gauss.sampler.sample_planes_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (work : sampler.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sampler.Work)
    sampler.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done work)
  | some p =>
    let i ← Slice.index_usize words p
    let a ← Array.update work.planes p i
    ok (cont (iter1, { work with planes := a }))

/-- [gauss::sampler::sample_planes]: loop 0:
    Source: 'common/gauss/src/sampler.rs' -/
@[rust_loop]
def _root_.gauss.sampler.sample_planes_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (work : sampler.Work) :
  Result sampler.Work
  := do
  loop
    (fun (iter1, work1) => sampler.sample_planes_loop.body words iter1 work1)
    (iter, work)

/-- [gauss::sampler::sample_planes]:
    Source: 'common/gauss/src/sampler.rs' -/
def _root_.gauss.sampler.sample_planes
  (w : width.Width) (words : Slice Std.U64)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i := Slice.len out
  let lanes ← 4#usize * i
  let a := Array.repeat 7616#usize 0#u64
  let a1 := Array.repeat 256#usize sampler.ZERO
  let a2 := Array.repeat 16#usize sampler.ZERO
  let a3 := Array.repeat 64#usize a2
  let a4 := Array.repeat 104#usize sampler.ZERO
  let a5 := Array.repeat 5#usize 0#u64
  let i1 := Slice.len words
  let work ←
    sampler.sample_planes_loop { start := 0#usize, «end» := i1 } words
      {
        planes := a,
        cells := a1,
        sets := a3,
        entry := a4,
        ties := { low := 0#u64, high := 0#u64, four := 0#u64 },
        fill := a5
      }
  let i2 ← 48#usize * lanes
  let i3 ← i2 + 177#usize
  let (work1, out1) ← sampler.part work w lanes 0#usize i3 out
  ok (work1.ties.four != 0#u64, out1)

/-- Trait implementation: [gauss::sampler::{impl core::ops::drop::Drop for gauss::sampler::Work}]
    Source: 'common/gauss/src/sampler.rs' -/
@[reducible]
def _root_.gauss.sampler.Work.Insts.CoreOpsDropDrop : core.ops.drop.Drop sampler.Work := {
  drop := sampler.Work.Insts.CoreOpsDropDrop.drop
}

end gauss
