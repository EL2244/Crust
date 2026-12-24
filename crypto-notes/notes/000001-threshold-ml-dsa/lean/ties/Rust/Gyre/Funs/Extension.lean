-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::extension::ZERO]
    Source: 'gyre/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.gyre.extension.ZERO : Array Std.U32 16#usize := Array.repeat 16#usize 0#u32

/-- [gyre::extension::times]: loop body 1:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.times_loop0_loop0.body
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some j =>
    let i1 ← i + j
    let i2 ← Array.index_usize wide i1
    let i3 ← Array.index_usize a i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← Array.index_usize b j
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (core.num.U64.wrapping_mul i4 i6)
    let i8 ← lift (core.num.U64.wrapping_add i2 i7)
    let i9 ← i + j
    let a1 ← Array.update wide i9 i8
    ok (cont (iter1, a1))

/-- [gyre::extension::times]: loop 1:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 16#usize)
  (b : Array Std.U32 16#usize) (wide : Array Std.U64 32#usize) (i : Std.Usize)
  :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, wide1) => extension.times_loop0_loop0.body a b i iter1 wide1)
    (iter, wide)

/-- [gyre::extension::times]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.times_loop0.body
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let wide1 ←
      extension.times_loop0_loop0 { start := 0#usize, «end» := 16#usize } a b
        wide i
    ok (cont (iter1, wide1))

/-- [gyre::extension::times]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.times_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 16#usize)
  (b : Array Std.U32 16#usize) (wide : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, wide1) => extension.times_loop0.body a b iter1 wide1)
    (iter, wide)

/-- [gyre::extension::times]: loop body 2:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.times_loop1.body
  (wide : Array Std.U64 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize wide i
    let i2 ← i + 16#usize
    let i3 ← Array.index_usize wide i2
    let i4 ← mldsa.ring.reduce i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_mul 10#u64 i5)
    let i7 ← lift (core.num.U64.wrapping_add i1 i6)
    let i8 ← mldsa.ring.reduce i7
    let a ← Array.update out i i8
    ok (cont (iter1, a))

/-- [gyre::extension::times]: loop 2:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.times_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 32#usize)
  (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.times_loop1.body wide iter1 out1)
    (iter, out)

/-- [gyre::extension::times]:
    Source: 'gyre/src/extension.rs' -/
def _root_.gyre.extension.times
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  let wide := Array.repeat 32#usize 0#u64
  let wide1 ←
    extension.times_loop0 { start := 0#usize, «end» := 16#usize } a b wide
  extension.times_loop1 { start := 0#usize, «end» := 16#usize } wide1
    extension.ZERO

/-- [gyre::extension::scaled]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.scaled_loop.body
  (s : Std.U32) (a : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← mldsa.ring.mul s i1
    let a1 ← Array.update out i i2
    ok (cont (iter1, a1))

/-- [gyre::extension::scaled]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.U32)
  (a : Array Std.U32 16#usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.scaled_loop.body s a iter1 out1)
    (iter, out)

/-- [gyre::extension::scaled]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre.extension.scaled
  (s : Std.U32) (a : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  extension.scaled_loop { start := 0#usize, «end» := 16#usize } s a
    extension.ZERO

/-- [gyre::extension::minus]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.minus_loop.body
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← mldsa.ring.sub i1 i2
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [gyre::extension::minus]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.minus_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 16#usize)
  (b : Array Std.U32 16#usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.minus_loop.body a b iter1 out1)
    (iter, out)

/-- [gyre::extension::minus]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre.extension.minus
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  extension.minus_loop { start := 0#usize, «end» := 16#usize } a b
    extension.ZERO

/-- [gyre::extension::constant]:
    Source: 'gyre/src/extension.rs' -/
def _root_.gyre.extension.constant (a : Std.U32) : Result (Array Std.U32 16#usize) := do
  Array.update extension.ZERO 0#usize a

/-- [gyre::extension::settle]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.settle_loop.body
  (sum : Array Std.U64 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← mldsa.ring.reduce i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [gyre::extension::settle]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.settle_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 16#usize)
  (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.settle_loop.body sum iter1 out1)
    (iter, out)

/-- [gyre::extension::settle]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre.extension.settle
  (sum : Array Std.U64 16#usize) : Result (Array Std.U32 16#usize) := do
  extension.settle_loop { start := 0#usize, «end» := 16#usize } sum
    extension.ZERO

/-- [gyre::extension::gather]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.gather_loop.body
  (s : Std.U32) (a : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← lift (UScalar.cast .U64 s)
    let i3 ← Array.index_usize a i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let a1 ← Array.update sum i i6
    ok (cont (iter1, a1))

/-- [gyre::extension::gather]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.gather_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 16#usize)
  (s : Std.U32) (a : Array Std.U32 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => extension.gather_loop.body s a iter1 sum1)
    (iter, sum)

/-- [gyre::extension::gather]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre.extension.gather
  (sum : Array Std.U64 16#usize) (s : Std.U32) (a : Array Std.U32 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  extension.gather_loop { start := 0#usize, «end» := 16#usize } sum s a

/-- [gyre::extension::plus]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.plus_loop.body
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← mldsa.ring.add i1 i2
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [gyre::extension::plus]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.plus_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 16#usize)
  (b : Array Std.U32 16#usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.plus_loop.body a b iter1 out1)
    (iter, out)

/-- [gyre::extension::plus]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre.extension.plus
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  extension.plus_loop { start := 0#usize, «end» := 16#usize } a b
    extension.ZERO

/-- [gyre::extension::read]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre.extension.read_loop.body
  (v : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize v i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [gyre::extension::read]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre.extension.read_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  («at» : Std.Usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.read_loop.body v «at» iter1 out1)
    (iter, out)

/-- [gyre::extension::read]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre.extension.read
  (v : Slice Std.U32) («at» : Std.Usize) :
  Result (Array Std.U32 16#usize)
  := do
  extension.read_loop { start := 0#usize, «end» := 16#usize } v «at»
    extension.ZERO

end gyre
