-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::accept::wide_add]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.wide_add_loop.body
  (x : Array Std.U64 5#usize) (y : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 5#usize)
  (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × Std.U128) ((Array Std.U64 5#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, carry))
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← Array.index_usize y k
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i1 + i3
    let s ← i4 + carry
    let i5 ← lift (UScalar.cast .U64 s)
    let a ← Array.update out k i5
    let carry1 ← s >>> 64#i32
    ok (cont (iter1, a, carry1))

/-- [rime::accept::wide_add]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.wide_add_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 5#usize)
  (y : Array Std.U64 5#usize) (out : Array Std.U64 5#usize) (carry : Std.U128)
  :
  Result ((Array Std.U64 5#usize) × Std.U128)
  := do
  loop
    (fun (iter1, out1, carry1) => accept.wide_add_loop.body x y iter1 out1
      carry1)
    (iter, out, carry)

/-- [rime::accept::wide_add]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.wide_add
  (x : Array Std.U64 5#usize) (y : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  let out := Array.repeat 5#usize 0#u64
  let (out1, carry) ←
    accept.wide_add_loop { start := 0#usize, «end» := 5#usize } x y out 0#u128
  massert (carry = 0#u128)
  ok out1

/-- [rime::accept::wide_sub]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.wide_sub_loop.body
  (x : Array Std.U64 5#usize) (y : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 5#usize)
  (borrow : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × Std.U128) ((Array Std.U64 5#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, borrow))
  | some k =>
    let i ← 1#u128 <<< 64#i32
    let i1 ← Array.index_usize x k
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i + i2
    let i4 ← Array.index_usize y k
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i3 - i5
    let s ← i6 - borrow
    let i7 ← lift (UScalar.cast .U64 s)
    let a ← Array.update out k i7
    let i8 ← s >>> 64#i32
    let borrow1 ← 1#u128 - i8
    ok (cont (iter1, a, borrow1))

/-- [rime::accept::wide_sub]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.wide_sub_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 5#usize)
  (y : Array Std.U64 5#usize) (out : Array Std.U64 5#usize) (borrow : Std.U128)
  :
  Result ((Array Std.U64 5#usize) × Std.U128)
  := do
  loop
    (fun (iter1, out1, borrow1) => accept.wide_sub_loop.body x y iter1 out1
      borrow1)
    (iter, out, borrow)

/-- [rime::accept::wide_sub]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.wide_sub
  (x : Array Std.U64 5#usize) (y : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  let out := Array.repeat 5#usize 0#u64
  let (out1, borrow) ←
    accept.wide_sub_loop { start := 0#usize, «end» := 5#usize } x y out 0#u128
  massert (borrow = 0#u128)
  ok out1

/-- [rime::accept::wide_div]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.wide_div_loop.body
  (x : Array Std.U64 5#usize) (d : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 5#usize)
  (rem : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × Std.U128) ((Array Std.U64 5#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, rem))
  | some step =>
    let k ← 4#usize - step
    let i ← 1#u128 <<< 64#i32
    let i1 ← rem * i
    let i2 ← Array.index_usize x k
    let i3 ← lift (UScalar.cast .U128 i2)
    let cur ← i1 + i3
    let i4 ← lift (UScalar.cast .U128 d)
    let i5 ← cur / i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let a ← Array.update out k i6
    let i7 ← lift (UScalar.cast .U128 d)
    let rem1 ← cur % i7
    ok (cont (iter1, a, rem1))

/-- [rime::accept::wide_div]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.wide_div_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 5#usize)
  (d : Std.U64) (out : Array Std.U64 5#usize) (rem : Std.U128) :
  Result ((Array Std.U64 5#usize) × Std.U128)
  := do
  loop
    (fun (iter1, out1, rem1) => accept.wide_div_loop.body x d iter1 out1 rem1)
    (iter, out, rem)

/-- [rime::accept::wide_div]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.wide_div
  (x : Array Std.U64 5#usize) (d : Std.U64) :
  Result ((Array Std.U64 5#usize) × Std.U128)
  := do
  let out := Array.repeat 5#usize 0#u64
  accept.wide_div_loop { start := 0#usize, «end» := 5#usize } x d out 0#u128

/-- [rime::accept::add_row]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.add_row_loop.body
  (x : Std.U64) (p : Array Std.U64 5#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (prod : Array Std.U64 8#usize)
  (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × Std.U128) ((Array Std.U64 8#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (prod, carry))
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize prod i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (UScalar.cast .U128 x)
    let i5 ← Array.index_usize p j
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i4 * i6
    let i8 ← i3 + i7
    let cur ← i8 + carry
    let i9 ← i + j
    let i10 ← lift (UScalar.cast .U64 cur)
    let a ← Array.update prod i9 i10
    let carry1 ← cur >>> 64#i32
    ok (cont (iter1, a, carry1))

/-- [rime::accept::add_row]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (prod : Array Std.U64 8#usize)
  (x : Std.U64) (p : Array Std.U64 5#usize) (i : Std.Usize) (carry : Std.U128)
  :
  Result ((Array Std.U64 8#usize) × Std.U128)
  := do
  loop
    (fun (iter1, prod1, carry1) => accept.add_row_loop.body x p i iter1 prod1
      carry1)
    (iter, prod, carry)

/-- [rime::accept::add_row]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.add_row
  (prod : Array Std.U64 8#usize) (x : Std.U64) (p : Array Std.U64 5#usize)
  (i : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let (prod1, carry) ←
    accept.add_row_loop { start := 0#usize, «end» := 4#usize } prod x p i
      0#u128
  let i1 ← i + 4#usize
  let i2 ← lift (UScalar.cast .U64 carry)
  Array.update prod1 i1 i2

/-- [rime::accept::wide_square]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.wide_square_loop.body
  (p : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (prod : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done prod)
  | some i =>
    let i1 ← Array.index_usize p i
    let prod1 ← accept.add_row prod i1 p i
    ok (cont (iter1, prod1))

/-- [rime::accept::wide_square]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.wide_square_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 5#usize)
  (prod : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, prod1) => accept.wide_square_loop.body p iter1 prod1)
    (iter, prod)

/-- [rime::accept::wide_square]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.wide_square
  (p : Array Std.U64 5#usize) : Result (Array Std.U64 5#usize) := do
  let i ← Array.index_usize p 4#usize
  massert (i = 0#u64)
  let prod := Array.repeat 8#usize 0#u64
  let prod1 ←
    accept.wide_square_loop { start := 0#usize, «end» := 4#usize } p prod
  let i1 ← Array.index_usize prod1 4#usize
  let i2 ← Array.index_usize prod1 5#usize
  let i3 ← Array.index_usize prod1 6#usize
  let i4 ← Array.index_usize prod1 7#usize
  ok (Array.make 5#usize [ i1, i2, i3, i4, 0#u64 ])

/-- [rime::accept::first_power]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.first_power_loop.body
  (z : Std.U64) (unit : Std.U64) (iter : core.ops.range.Range Std.U64)
  (p : Array Std.U64 5#usize) (u : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × (Array Std.U64 5#usize)
    × (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done p)
  | some step =>
    let (shifted, lost) ← accept.wide_div u unit
    let i ← step + 1#u64
    let i1 ← z * i
    let (q, more) ← accept.wide_div shifted i1
    let i2 ← step % 2#u64
    if i2 = 0#u64
    then
      let i3 ← lost + more
      let up ← if i3 > 0#u128
               then ok 1#u64
               else ok 0#u64
      let u1 ←
        accept.wide_add q
          (Array.make 5#usize [ up, 0#u64, 0#u64, 0#u64, 0#u64 ])
      let p1 ← accept.wide_sub p u1
      ok (cont (iter1, p1, u1))
    else let p1 ← accept.wide_add p q
         ok (cont (iter1, p1, q))

/-- [rime::accept::first_power]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.first_power_loop
  (iter : core.ops.range.Range Std.U64) (z : Std.U64) (unit : Std.U64)
  (p : Array Std.U64 5#usize) (u : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, p1, u1) => accept.first_power_loop.body z unit iter1 p1 u1)
    (iter, p, u)

/-- [rime::accept::first_power]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.first_power
  (z : Std.U64) (unit : Std.U64) : Result (Array Std.U64 5#usize) := do
  let i ← 1#u64 <<< 61#i32
  massert (z < i)
  let p ←
    accept.first_power_loop { start := 0#u64, «end» := 8#u64 } z unit
      (Array.make 5#usize [ 0#u64, 0#u64, 0#u64, 0#u64, 1#u64 ])
      (Array.make 5#usize [ 0#u64, 0#u64, 0#u64, 0#u64, 1#u64 ])
  accept.wide_sub p (Array.make 5#usize [ 32#u64, 0#u64, 0#u64, 0#u64, 0#u64 ])

/-- [rime::accept::trials]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.trials_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 5#usize)
  (t : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × (Array Std.U64 64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let i ← Array.index_usize p 3#usize
    let a ← Array.update t j i
    let p1 ← accept.wide_square p
    ok (cont (iter1, p1, a))

/-- [rime::accept::trials]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.trials_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 5#usize)
  (t : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, p1, t1) => accept.trials_loop.body iter1 p1 t1)
    (iter, p, t)

/-- [rime::accept::trials]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.trials (z : Std.U64) : Result (Array Std.U64 64#usize) := do
  let p ← accept.first_power z 1#u64
  let t := Array.repeat 64#usize 0#u64
  accept.trials_loop { start := 0#usize, «end» := 64#usize } p t

/-- [rime::accept::exps]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.exps_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 5#usize)
  (t : Array Std.U128 80#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × (Array Std.U128 80#usize)) (Array Std.U128 80#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let i ← Array.index_usize p 3#usize
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← 1#u128 <<< 64#i32
    let i3 ← i1 * i2
    let i4 ← Array.index_usize p 2#usize
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i3 + i5
    let i7 ← i6 >>> 32#i32
    let a ← Array.update t j i7
    let p1 ← accept.wide_square p
    ok (cont (iter1, p1, a))

/-- [rime::accept::exps]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.exps_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 5#usize)
  (t : Array Std.U128 80#usize) :
  Result (Array Std.U128 80#usize)
  := do
  loop
    (fun (iter1, p1, t1) => accept.exps_loop.body iter1 p1 t1)
    (iter, p, t)

/-- [rime::accept::exps]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.exps (z : Std.U64) : Result (Array Std.U128 80#usize) := do
  let i ← 1#u64 <<< 32#i32
  let p ← accept.first_power z i
  let t := Array.repeat 80#usize 0#u128
  accept.exps_loop { start := 0#usize, «end» := 80#usize } p t

/-- [rime::accept::energy]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.energy (w : arith.Pair) : Result Std.I64 := do
  let s := alloc.vec.Vec.deref w.one
  let s1 := alloc.vec.Vec.deref w.one
  let i ← arith.dots s s1
  let s2 := alloc.vec.Vec.deref w.two
  let s3 := alloc.vec.Vec.deref w.two
  let i1 ← arith.dots s2 s3
  let i2 ← 2#i64 * i1
  i + i2

/-- [rime::accept::exponent]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.exponent
  (den : Std.U64) (ln_mz : Std.U64) (nonce : arith.Pair) (w : arith.Pair)
  (q : Std.I64) :
  Result Std.I64
  := do
  let i ← lift (UScalar.hcast .I64 den)
  let i1 ← 2#i64 * i
  let s := alloc.vec.Vec.deref nonce.one
  let s1 := alloc.vec.Vec.deref w.one
  let i2 ← arith.dots s s1
  let s2 := alloc.vec.Vec.deref nonce.two
  let s3 := alloc.vec.Vec.deref w.two
  let i3 ← arith.dots s2 s3
  let i4 ← 8#i64 * i3
  let i5 ← i2 + i4
  let i6 ← i1 * i5
  let i7 ← i6 + q
  let i8 ← lift (UScalar.hcast .I64 ln_mz)
  i7 + i8

/-- [rime::accept::accept]: loop body 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop_body]
def _root_.rime.accept.accept_loop.body
  (t : Array Std.U64 64#usize) (words : Array Std.U64 64#usize)
  (iter : core.ops.range.Range Std.Usize) (passed : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done passed)
  | some j =>
    let i ← Array.index_usize words j
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← Array.index_usize t j
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (core.num.U128.wrapping_sub i1 i3)
    let i5 ← i4 >>> 127#i32
    let below ← lift (UScalar.cast .U64 i5)
    let i6 ← core.hint.black_box below
    let i7 ← i6 <<< j
    let passed1 ← lift (passed ||| i7)
    ok (cont (iter1, passed1))

/-- [rime::accept::accept]: loop 0:
    Source: 'rime/src/accept.rs' -/
@[rust_loop]
def _root_.rime.accept.accept_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U64 64#usize)
  (words : Array Std.U64 64#usize) (passed : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, passed1) => accept.accept_loop.body t words iter1 passed1)
    (iter, passed)

/-- [rime::accept::accept]:
    Source: 'rime/src/accept.rs' -/
def _root_.rime.accept.accept
  (t : Array Std.U64 64#usize) (e : Std.I64) (words : Array Std.U64 64#usize) :
  Result Bool
  := do
  let passed ←
    accept.accept_loop { start := 0#usize, «end» := 64#usize } t words 0#u64
  let i ← e >>> 63#i32
  let i1 ← lift (~~~ i)
  let i2 ← lift (e &&& i1)
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← lift (~~~ passed)
  let i5 ← lift (i3 &&& i4)
  ok (i5 = 0#u64)

end rime
