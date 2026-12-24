-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedFromWord
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::keycheck::RESERVE]
    Source: 'ogive/src/keycheck.rs' -/
@[global_simps, irreducible]
def _root_.ogive.keycheck.RESERVE : Result Std.U64 := 1183#u64 * 1183#u64

/-- [ogive::keycheck::FILTER]
    Source: 'ogive/src/keycheck.rs' -/
@[global_simps, irreducible] def _root_.ogive.keycheck.FILTER : Std.I128 := 1250#i128

/-- [ogive::keycheck::lagged]: loop body 0:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.ogive.keycheck.lagged_loop.body
  (x : Array Std.I32 256#usize) (turned : Array Std.I32 512#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← «at» + j
    let i2 ← Array.index_usize turned i1
    let i3 ← lift (core.num.I32.wrapping_mul i i2)
    let s1 ← lift (core.num.I32.wrapping_add s i3)
    ok (cont (iter1, s1))

/-- [ogive::keycheck::lagged]: loop 0:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop]
def _root_.ogive.keycheck.lagged_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (turned : Array Std.I32 512#usize) («at» : Std.Usize) (s : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, s1) => keycheck.lagged_loop.body x turned «at» iter1 s1)
    (iter, s)

/-- [ogive::keycheck::lagged]:
    Source: 'ogive/src/keycheck.rs' -/
def _root_.ogive.keycheck.lagged
  (x : Array Std.I32 256#usize) (turned : Array Std.I32 512#usize)
  («at» : Std.Usize) :
  Result Std.I64
  := do
  let s ←
    keycheck.lagged_loop { start := 0#usize, «end» := 256#usize } x turned «at»
      0#i32
  ok (core.convert.num.FromI64I32.from s)

/-- [ogive::keycheck::add_correlation]: loop body 0:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.ogive.keycheck.add_correlation_loop0.body
  (x : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I32 512#usize))) (wipe.Wiped (Array Std.I32 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← core.num.I32.wrapping_neg i
    let a ← Array.update turned j i1
    let i2 ← Array.index_usize x j
    let i3 ← 256#usize + j
    let a1 ← Array.update a i3 i2
    ok (cont (iter1, a1))

/-- [ogive::keycheck::add_correlation]: loop 0:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop]
def _root_.ogive.keycheck.add_correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (wipe.Wiped (Array Std.I32 512#usize))
  := do
  loop
    (fun (iter1, turned1) => keycheck.add_correlation_loop0.body x iter1
      turned1)
    (iter, turned)

/-- [ogive::keycheck::add_correlation]: loop body 1:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.ogive.keycheck.add_correlation_loop1.body
  (weight : Std.I64) (x : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 128#usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize) × (wipe.Wiped (Array Std.I32 512#usize))) (Array Std.I64
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some d =>
    let i ← Array.index_usize a d
    let i1 ← 256#usize - d
    let i2 ← keycheck.lagged x turned i1
    let i3 ← lift (core.num.I64.wrapping_mul weight i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let a1 ← Array.update a d i4
    ok (cont (iter1, a1, turned))

/-- [ogive::keycheck::add_correlation]: loop 1:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop]
def _root_.ogive.keycheck.add_correlation_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I64)
  (x : Array Std.I32 256#usize) (a : Array Std.I64 128#usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, a1, turned1) => keycheck.add_correlation_loop1.body weight x
      iter1 a1 turned1)
    (iter, a, turned)

/-- [ogive::keycheck::add_correlation]:
    Source: 'ogive/src/keycheck.rs' -/
def _root_.ogive.keycheck.add_correlation
  (weight : Std.I64) (x : Array Std.I32 256#usize)
  (a : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  let a1 := Array.repeat 512#usize 0#i32
  let turned ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 512#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a1
  let turned1 ←
    keycheck.add_correlation_loop0 { start := 0#usize, «end» := 256#usize } x
      turned
  keycheck.add_correlation_loop1 { start := 0#usize, «end» := 128#usize }
    weight x a turned1

/-- [ogive::keycheck::passes]: loop body 0:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.ogive.keycheck.passes_loop0.body
  (x : rime.parts.Vector) (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I64 128#usize))) (wipe.Wiped (Array Std.I64 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let s ← rime.parts.Vector.one x
    let a1 ← Slice.index_usize s l
    let a2 ← keycheck.add_correlation 1#i64 a1 a
    ok (cont (iter1, a2))

/-- [ogive::keycheck::passes]: loop 0:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop]
def _root_.ogive.keycheck.passes_loop0
  (iter : core.ops.range.Range Std.Usize) (x : rime.parts.Vector)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (wipe.Wiped (Array Std.I64 128#usize))
  := do
  loop
    (fun (iter1, a1) => keycheck.passes_loop0.body x iter1 a1)
    (iter, a)

/-- [ogive::keycheck::passes]: loop body 1:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.ogive.keycheck.passes_loop1.body
  (x : rime.parts.Vector) (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I64 128#usize))) (wipe.Wiped (Array Std.I64 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let s ← rime.parts.Vector.two x
    let a1 ← Slice.index_usize s l
    let a2 ← keycheck.add_correlation 32#i64 a1 a
    ok (cont (iter1, a2))

/-- [ogive::keycheck::passes]: loop 1:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop]
def _root_.ogive.keycheck.passes_loop1
  (iter : core.ops.range.Range Std.Usize) (x : rime.parts.Vector)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (wipe.Wiped (Array Std.I64 128#usize))
  := do
  loop
    (fun (iter1, a1) => keycheck.passes_loop1.body x iter1 a1)
    (iter, a)

/-- [ogive::keycheck::passes]: loop body 2:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop_body]
def _root_.ogive.keycheck.passes_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) (spread : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I64 128#usize)) × Std.I128) ((wipe.Wiped (Array Std.I64 128#usize)) ×
    Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, spread))
  | some d =>
    let i ← Array.index_usize a d
    let i1 ← lift (core.convert.num.FromI128I64.from i)
    let i2 ← Array.index_usize a d
    let i3 ← lift (core.convert.num.FromI128I64.from i2)
    let i4 ← lift (core.num.I128.wrapping_mul i1 i3)
    let spread1 ← lift (core.num.I128.wrapping_add spread i4)
    ok (cont (iter1, a, spread1))

/-- [ogive::keycheck::passes]: loop 2:
    Source: 'ogive/src/keycheck.rs' -/
@[rust_loop]
def _root_.ogive.keycheck.passes_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) (spread : Std.I128) :
  Result ((wipe.Wiped (Array Std.I64 128#usize)) × Std.I128)
  := do
  loop
    (fun (iter1, a1, spread1) => keycheck.passes_loop2.body iter1 a1 spread1)
    (iter, a, spread)

/-- [ogive::keycheck::passes]:
    Source: 'ogive/src/keycheck.rs' -/
def _root_.ogive.keycheck.passes
  (row : params.Row) (x : rime.parts.Vector) : Result Bool := do
  let a := Array.repeat 128#usize 0#i64
  let a1 ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← rime.parts.Vector.one x
  let i := Slice.len s
  let a2 ← keycheck.passes_loop0 { start := 0#usize, «end» := i } x a1
  let s1 ← rime.parts.Vector.two x
  let i1 := Slice.len s1
  let a3 ← keycheck.passes_loop1 { start := 0#usize, «end» := i1 } x a2
  let (a4, spread) ←
    keycheck.passes_loop2 { start := 1#usize, «end» := 128#usize } a3 0#i128
  let i2 ← 288#u64 * row.bnd
  let i3 ← i2 * row.bnd
  let i4 ← keycheck.RESERVE
  let i5 ← row.v - i4
  let i6 ← i3 * i5
  let most ← I128.Insts.CoreConvertFromU64.from i6
  let i7 ← Array.index_usize a4 0#usize
  let i8 ← lift (core.convert.num.FromI128I64.from i7)
  let i9 ← lift (core.num.I128.wrapping_mul i8 4900000000#i128)
  let room ← lift (core.num.I128.wrapping_sub most i9)
  let i10 ← lift (core.num.I128.wrapping_mul room room)
  let i11 ← 4#i128 * keycheck.FILTER
  let i12 ← i11 * 10000000000000000#i128
  let i13 ← lift (core.num.I128.wrapping_mul spread i12)
  let left ← lift (core.num.I128.wrapping_sub i10 i13)
  let i14 ← lift (room ||| left)
  let i15 ← i14 >>> 127#i32
  ok (i15 = 0#i128)

end ogive
