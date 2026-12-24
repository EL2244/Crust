-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Gate
import Rust.Graupel.Funs.Sharing
import Rust.Graupel.Funs.Wire
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::lock::UNLOCK_KEY]
    Source: 'graupel/core/src/lock.rs' -/
@[global_simps, irreducible] def _root_.graupel.lock.UNLOCK_KEY : Std.Usize := 32#usize

/-- [graupel::lock::{graupel::lock::Layout}::of]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.Layout.of (signers : Std.Usize) : Result lock.Layout := do
  let bits ←
    if signers <= 8#usize
    then ok 4#usize
    else if signers <= 32#usize
         then ok 3#usize
         else ok 2#usize
  let i ← 8#usize * lock.UNLOCK_KEY
  let i1 ← i + bits
  let i2 ← i1 - 1#usize
  let own ← i2 / bits
  let i3 ← lift (UScalar.cast .U32 bits)
  let i4 ← own * signers
  ok { bits := i3, own, count := i4 }

/-- [graupel::lock::MODULUS]
    Source: 'graupel/core/src/lock.rs' -/
@[global_simps, irreducible]
def _root_.graupel.lock.MODULUS : Result Std.U64 := 1#u64 <<< 11#i32

/-- [graupel::lock::{graupel::lock::Layout}::read_key]: loop body 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.Layout.read_key_loop.body
  (i : Std.Usize) (place : Std.Usize) (sum : Slice Std.U64) (step : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (symbols : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done symbols)
  | some n =>
    let i1 ← i * place
    let i2 ← i1 + n
    let i3 ← Slice.index_usize sum i2
    let i4 ← step / 2#u64
    let i5 ← i3 + i4
    let i6 ← lock.MODULUS
    let i7 ← i5 % i6
    let i8 ← i7 / step
    let symbols1 ← alloc.vec.Vec.push symbols i8
    ok (cont (iter1, symbols1))

/-- [graupel::lock::{graupel::lock::Layout}::read_key]: loop 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.Layout.read_key_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (place : Std.Usize)
  (sum : Slice Std.U64) (step : Std.U64) (symbols : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, symbols1) => lock.Layout.read_key_loop.body i place sum step
      iter1 symbols1)
    (iter, symbols)

/-- [graupel::lock::{graupel::lock::Layout}::read_key]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.Layout.read_key
  (self : lock.Layout) (place : Std.Usize) (sum : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lock.MODULUS
  let step ← i >>> self.bits
  let symbols := alloc.vec.Vec.with_capacity Std.U64 self.own
  let symbols1 ←
    lock.Layout.read_key_loop { start := 0#usize, «end» := self.own } 
      self.own place sum step symbols
  let s := alloc.vec.Vec.deref symbols1
  let i1 ← 1#u64 <<< self.bits
  let key1 ← wire.write (alloc.vec.Vec.new Std.U8) s i1
  alloc.vec.Vec.truncate Global key1 lock.UNLOCK_KEY

/-- [graupel::lock::COLUMNS]
    Source: 'graupel/core/src/lock.rs' -/
@[global_simps, irreducible] def _root_.graupel.lock.COLUMNS : Std.Usize := 4#usize

/-- [graupel::lock::{graupel::lock::Layout}::symbol]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.Layout.symbol
  (self : lock.Layout) (key1 : Slice Std.U8) (n : Std.Usize) :
  Result Std.U64
  := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let «at» ← i * n
  let i1 ← «at» / 8#usize
  let i2 ← i1 + 1#usize
  let i3 := Slice.len key1
  let next ←
    if i2 < i3
    then
      do
      let i4 ← «at» / 8#usize
      let i5 ← i4 + 1#usize
      Slice.index_usize key1 i5
    else ok 0#u8
  let i4 ← «at» / 8#usize
  let i5 ← Slice.index_usize key1 i4
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← lift (UScalar.cast .U64 next)
  let i8 ← 256#u64 * i7
  let i9 ← i6 + i8
  let i10 ← «at» % 8#usize
  let i11 ← i9 >>> i10
  let i12 ← 1#u64 <<< self.bits
  let i13 ← i12 - 1#u64
  ok (i11 &&& i13)

/-- [graupel::lock::{graupel::lock::Layout}::add_key]: loop body 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.Layout.add_key_loop.body
  (i : Std.U32) (i1 : Std.Usize) (i2 : Std.Usize) (key1 : Slice Std.U8)
  (first : Std.Usize) (step : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some n =>
    let i3 ← first + n
    let i4 ← Slice.index_usize x i3
    let i5 ← lock.Layout.symbol { bits := i, own := i1, count := i2 } key1 n
    let i6 ← lift (core.num.U64.wrapping_mul i5 step)
    let i7 ← lift (core.num.U64.wrapping_add i4 i6)
    let i8 ← lock.MODULUS
    let i9 ← i8 - 1#u64
    let i10 ← first + n
    let i11 ← lift (i7 &&& i9)
    let s ← Slice.update x i10 i11
    ok (cont (iter1, s))

/-- [graupel::lock::{graupel::lock::Layout}::add_key]: loop 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.Layout.add_key_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (i1 : Std.Usize)
  (i2 : Std.Usize) (key1 : Slice Std.U8) (x : Slice Std.U64)
  (first : Std.Usize) (step : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => lock.Layout.add_key_loop.body i i1 i2 key1 first step
      iter1 x1)
    (iter, x)

/-- [graupel::lock::{graupel::lock::Layout}::add_key]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.Layout.add_key
  (self : lock.Layout) (place : Std.Usize) (key1 : Slice Std.U8)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let first ← self.own * place
  let i ← lock.MODULUS
  let step ← i >>> self.bits
  lock.Layout.add_key_loop { start := 0#usize, «end» := self.own } self.bits
    self.own self.count key1 x first step

/-- [graupel::lock::matrix]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.matrix
  (context : lock.Context) (k : Std.Usize) (rows : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let (context1, digit) ←
    if k < 4#usize
    then
      do
      let a ← gate.POWERS
      let i ← 3#usize - k
      let i1 ← Array.index_usize a i
      let i2 ← context.v / i1
      let i3 ← i2 % gate.P
      let i4 ← lift (UScalar.cast .Usize i3)
      ok (context, some i4)
    else ok (context, none)
  let s ← lift (Array.to_slice context1.c_tilde)
  let i ← rows * lock.COLUMNS
  let i1 ← i * graupel_fhe.kernel.ROW
  hash.lock_matrix context1.batch context1.attempt s k digit i1

/-- [graupel::lock::matrices]: loop body 3:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.matrices_loop0_loop0_loop0_loop0.body
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (row : Std.Usize)
  (column : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (polynomial : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done polynomial)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) values
    let i ← row * lock.COLUMNS
    let i1 ← i + column
    let i2 ← i1 * graupel_fhe.kernel.ROW
    let i3 ← i2 + j
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← gate.P / 2#u64
    let i7 ← lift (UScalar.hcast .I64 i6)
    let i8 ← i5 - i7
    let polynomial1 ← alloc.vec.Vec.push polynomial i8
    ok (cont (iter1, polynomial1))

/-- [graupel::lock::matrices]: loop 3:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.matrices_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (row : Std.Usize)
  (column : Std.Usize) (polynomial : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, polynomial1) => lock.matrices_loop0_loop0_loop0_loop0.body
      values row column iter1 polynomial1)
    (iter, polynomial)

/-- [graupel::lock::matrices]: loop body 2:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.matrices_loop0_loop0_loop0.body
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.I64)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some column =>
    let polynomial :=
      alloc.vec.Vec.with_capacity Std.I64 graupel_fhe.kernel.ROW
    let polynomial1 ←
      lock.matrices_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := graupel_fhe.kernel.ROW } values row column
        polynomial
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.I64))) all row
    let v1 ← alloc.vec.Vec.push v polynomial1
    let all1 := index_mut_back v1
    ok (cont (iter1, all1))

/-- [graupel::lock::matrices]: loop 2:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.matrices_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (row : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, all1) => lock.matrices_loop0_loop0_loop0.body values row iter1
      all1)
    (iter, all)

/-- [graupel::lock::matrices]: loop body 1:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.matrices_loop0_loop0.body
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.I64)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some row =>
    let all1 ←
      lock.matrices_loop0_loop0_loop0
        { start := 0#usize, «end» := lock.COLUMNS } all values row
    ok (cont (iter1, all1))

/-- [graupel::lock::matrices]: loop 1:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.matrices_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, all1) => lock.matrices_loop0_loop0.body values iter1 all1)
    (iter, all)

/-- [graupel::lock::matrices]: loop body 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.matrices_loop0.body
  (context : lock.Context) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.I64)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let values ← lock.matrix context k rows
    let all1 ←
      lock.matrices_loop0_loop0 { start := 0#usize, «end» := rows } all values
    ok (cont (iter1, all1))

/-- [graupel::lock::matrices]: loop 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.matrices_loop0
  (iter : core.ops.range.Range Std.Usize) (context : lock.Context)
  (rows : Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, all1) => lock.matrices_loop0.body context rows iter1 all1)
    (iter, all)

/-- [graupel::lock::matrices]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.matrices
  (context : lock.Context) (rows : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  let all ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec core.clone.CloneI64)) (alloc.vec.Vec.new
      (alloc.vec.Vec Std.I64)) rows
  lock.matrices_loop0 { start := 0#usize, «end» := graupel_fhe.lock.LOCK_KEYS }
    context rows all

/-- [graupel::lock::difference]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.difference
  (ring : graupel_fhe.opening.Ring)
  (statistic : graupel_fhe.opening.Ciphertext) (v : Std.U64) :
  Result graupel_fhe.opening.Ciphertext
  := do
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) statistic.c0
  let s := alloc.vec.Vec.deref v1
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let c0 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) statistic.c1
  let s1 := alloc.vec.Vec.deref v3
  let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let c1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v4
  let i ← gate.P4
  let i1 ← v % i
  let i2 ← gate.P4
  let i3 ← i2 - i1
  let i4 ← gate.P4
  let i5 ← i3 % i4
  let i6 ← gate.P4
  graupel_fhe.opening.Ring.add_constant ring { c0, c1 } i5 i6

/-- [graupel::lock::scales]: loop body 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.scales_loop.body
  (iter : core.ops.range.Range Std.Usize) (scales : Array Std.U64 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    20#usize)) (Array Std.U64 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scales)
  | some column =>
    let a ← gate.POWERS
    let i ← column / lock.COLUMNS
    let i1 ← i % 4#usize
    let i2 ← Array.index_usize a i1
    let a1 ← Array.update scales column i2
    ok (cont (iter1, a1))

/-- [graupel::lock::scales]: loop 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.scales_loop
  (iter : core.ops.range.Range Std.Usize) (scales : Array Std.U64 20#usize) :
  Result (Array Std.U64 20#usize)
  := do
  loop
    (fun (iter1, scales1) => lock.scales_loop.body iter1 scales1)
    (iter, scales)

/-- [graupel::lock::scales]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.scales : Result (Array Std.U64 20#usize) := do
  let scales := Array.repeat 20#usize 0#u64
  let i ← graupel_fhe.lock.LOCK_KEYS * lock.COLUMNS
  lock.scales_loop { start := 0#usize, «end» := i } scales

/-- [graupel::lock::share]: loop body 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop_body]
def _root_.graupel.lock.share_loop.body
  (ring : graupel_fhe.opening.Ring) (key1 : sharing.Weighted)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phases)
  | some k =>
    let c ← Array.index_usize products k
    let z ← sharing.Weighted.phase key1 ring c
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    let z1 ← graupel_fhe.opening.Ring.lock_coefficients ring s
    let phases1 ← alloc.vec.Vec.push phases z1
    ok (cont (iter1, phases1))

/-- [graupel::lock::share]: loop 0:
    Source: 'graupel/core/src/lock.rs' -/
@[rust_loop]
def _root_.graupel.lock.share_loop
  (iter : core.ops.range.Range Std.Usize) (ring : graupel_fhe.opening.Ring)
  (key1 : sharing.Weighted)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize)
  (phases : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, phases1) => lock.share_loop.body ring key1 products iter1
      phases1)
    (iter, phases)

/-- [graupel::lock::share]:
    Source: 'graupel/core/src/lock.rs' -/
def _root_.graupel.lock.share
  (ring : graupel_fhe.opening.Ring) (key1 : sharing.Weighted)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize)
  (context : lock.Context) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  := do
  let phases :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
      graupel_fhe.lock.LOCK_KEYS
  let phases1 ←
    lock.share_loop { start := 0#usize, «end» := graupel_fhe.lock.LOCK_KEYS }
      ring key1 products phases
  let i ← count + graupel_fhe.kernel.ROW
  let i1 ← i - 1#usize
  let i2 ← i1 / graupel_fhe.kernel.ROW
  let v ← lock.matrices context i2
  let s := alloc.vec.Vec.deref v
  let a ← lock.scales
  let s1 ← lift (Array.to_slice a)
  let multipliers ← graupel_fhe.opening.Ring.multipliers ring s s1
  let s2 := alloc.vec.Vec.deref phases1
  let lambda ← graupel_fhe.opening.Ring.multiply_columns ring multipliers s2
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) lambda
  let v2 ← alloc.vec.Vec.truncate Global v1 count
  ok (deref_mut_back v2)

end graupel
