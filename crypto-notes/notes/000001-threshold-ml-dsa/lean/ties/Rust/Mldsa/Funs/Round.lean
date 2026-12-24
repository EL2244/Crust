-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Params
import Rust.Mldsa.Funs.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::round::weight]: loop body 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop_body]
def _root_.mldsa.round.weight_loop.body
  (h : Array Bool 256#usize) (iter : core.ops.range.Range Std.Usize)
  (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some j =>
    let b ← Array.index_usize h j
    let i ← lift (UScalar.cast_fromBool .U32 b)
    let n1 ← lift (core.num.U32.wrapping_add n i)
    ok (cont (iter1, n1))

/-- [mldsa::round::weight]: loop 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop]
def _root_.mldsa.round.weight_loop
  (iter : core.ops.range.Range Std.Usize) (h : Array Bool 256#usize)
  (n : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, n1) => round.weight_loop.body h iter1 n1)
    (iter, n)

/-- [mldsa::round::weight]:
    Source: 'common/mldsa/src/round.rs' -/
@[reducible]
def _root_.mldsa.round.weight (h : Array Bool 256#usize) : Result Std.U32 := do
  round.weight_loop { start := 0#usize, «end» := 256#usize } h 0#u32

/-- [mldsa::round::power2round]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.power2round (r : Std.U32) : Result (Std.U32 × Std.I32) := do
  let i ← lift (core.num.U32.wrapping_add r 4095#u32)
  let r1 ← i >>> 13#i32
  let i1 ← lift (UScalar.hcast .I32 r)
  let i2 ← r1 <<< 13#i32
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← lift (core.num.I32.wrapping_sub i1 i3)
  ok (r1, i4)

/-- [mldsa::round::split]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.split
  (p : params.Params) (r : Std.U32) : Result (Std.U32 × Std.I32) := do
  let i ← p.gamma2 - 1#u32
  let i1 ← lift (core.num.U32.wrapping_add r i)
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (core.num.U64.wrapping_mul i2 p.cell_inverse)
  let i4 ← i3 >>> 44#i32
  let r1 ← lift (UScalar.cast .U32 i4)
  let i5 ← p.cells - 1#u32
  let i6 ← lift (core.num.U32.wrapping_sub i5 r1)
  let top ← i6 >>> 31#i32
  let i7 ← lift (UScalar.hcast .I32 r)
  let i8 ← 2#u32 * p.gamma2
  let i9 ← lift (core.num.U32.wrapping_mul r1 i8)
  let i10 ← lift (UScalar.hcast .I32 i9)
  let i11 ← lift (core.num.I32.wrapping_sub i7 i10)
  let i12 ← lift (UScalar.hcast .I32 top)
  let r0 ← lift (core.num.I32.wrapping_sub i11 i12)
  let i13 ← lift (core.num.U32.wrapping_mul p.cells top)
  let i14 ← lift (core.num.U32.wrapping_sub r1 i13)
  ok (i14, r0)

/-- [mldsa::round::decompose]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.decompose
  (set : params.Set) (r : Std.U32) : Result (Std.U32 × Std.I32) := do
  let p ← params.Set.params set
  round.split p r

/-- [mldsa::round::make_hint]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.make_hint
  (set : params.Set) (z : Std.U32) (r : Std.U32) : Result Bool := do
  let p ← params.Set.params set
  let (i, _) ← round.split p r
  let i1 ← ring.add r z
  let (i2, _) ← round.split p i1
  ok (i != i2)

/-- [mldsa::round::hinted]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.hinted
  (p : params.Params) (h : Bool) (r : Std.U32) : Result Std.U32 := do
  let (r1, r0) ← round.split p r
  if h
  then
    if r0 > 0#i32
    then let i ← r1 + 1#u32
         if i = p.cells
         then ok 0#u32
         else r1 + 1#u32
    else if r1 = 0#u32
         then p.cells - 1#u32
         else r1 - 1#u32
  else ok r1

/-- [mldsa::round::use_hint]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.use_hint
  (set : params.Set) (h : Bool) (r : Std.U32) : Result Std.U32 := do
  let p ← params.Set.params set
  round.hinted p h r

/-- [mldsa::round::power2rounds]: loop body 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop_body]
def _root_.mldsa.round.power2rounds_loop.body
  (t : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (t1 : Array Std.U32 256#usize) (t0 : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × (Array Std.I32 256#usize)) ((Array Std.U32 256#usize) × (Array
    Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some j =>
    let i ← Array.index_usize t j
    let (a, b) ← round.power2round i
    let a1 ← Array.update t1 j a
    let a2 ← Array.update t0 j b
    ok (cont (iter1, a1, a2))

/-- [mldsa::round::power2rounds]: loop 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop]
def _root_.mldsa.round.power2rounds_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 256#usize)
  (t1 : Array Std.U32 256#usize) (t0 : Array Std.I32 256#usize) :
  Result ((Array Std.U32 256#usize) × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, t11, t01) => round.power2rounds_loop.body t iter1 t11 t01)
    (iter, t1, t0)

/-- [mldsa::round::power2rounds]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.power2rounds
  (t : Array Std.U32 256#usize) :
  Result ((Array Std.U32 256#usize) × (Array Std.I32 256#usize))
  := do
  let t1 := Array.repeat 256#usize 0#u32
  let t0 := Array.repeat 256#usize 0#i32
  round.power2rounds_loop { start := 0#usize, «end» := 256#usize } t t1 t0

/-- [mldsa::round::high_bits]: loop body 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop_body]
def _root_.mldsa.round.high_bits_loop.body
  (w : Array Std.U32 256#usize) (p : params.Params)
  (iter : core.ops.range.Range Std.Usize) (w1 : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some j =>
    let i ← Array.index_usize w j
    let (i1, _) ← round.split p i
    let a ← Array.update w1 j i1
    ok (cont (iter1, a))

/-- [mldsa::round::high_bits]: loop 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop]
def _root_.mldsa.round.high_bits_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize)
  (p : params.Params) (w1 : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, w11) => round.high_bits_loop.body w p iter1 w11)
    (iter, w1)

/-- [mldsa::round::high_bits]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.high_bits
  (set : params.Set) (w : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let p ← params.Set.params set
  let w1 := Array.repeat 256#usize 0#u32
  round.high_bits_loop { start := 0#usize, «end» := 256#usize } w p w1

/-- [mldsa::round::low_bits]: loop body 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop_body]
def _root_.mldsa.round.low_bits_loop.body
  (w : Array Std.U32 256#usize) (p : params.Params)
  (iter : core.ops.range.Range Std.Usize) (w0 : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w0)
  | some j =>
    let i ← Array.index_usize w j
    let (_, i1) ← round.split p i
    let a ← Array.update w0 j i1
    ok (cont (iter1, a))

/-- [mldsa::round::low_bits]: loop 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop]
def _root_.mldsa.round.low_bits_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize)
  (p : params.Params) (w0 : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, w01) => round.low_bits_loop.body w p iter1 w01)
    (iter, w0)

/-- [mldsa::round::low_bits]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.low_bits
  (set : params.Set) (w : Array Std.U32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let p ← params.Set.params set
  let w0 := Array.repeat 256#usize 0#i32
  round.low_bits_loop { start := 0#usize, «end» := 256#usize } w p w0

/-- [mldsa::round::differences]: loop body 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop_body]
def _root_.mldsa.round.differences_loop.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (h : Array Bool 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    256#usize)) (Array Bool 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize b j
    let a1 ← Array.update h j (i != i1)
    ok (cont (iter1, a1))

/-- [mldsa::round::differences]: loop 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop]
def _root_.mldsa.round.differences_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) (h : Array Bool 256#usize) :
  Result (Array Bool 256#usize)
  := do
  loop
    (fun (iter1, h1) => round.differences_loop.body a b iter1 h1)
    (iter, h)

/-- [mldsa::round::differences]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.differences
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result (Array Bool 256#usize)
  := do
  let h := Array.repeat 256#usize false
  round.differences_loop { start := 0#usize, «end» := 256#usize } a b h

/-- [mldsa::round::use_hints]: loop body 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop_body]
def _root_.mldsa.round.use_hints_loop.body
  (h : Array Bool 256#usize) (w : Array Std.U32 256#usize) (p : params.Params)
  (iter : core.ops.range.Range Std.Usize) (w1 : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some j =>
    let b ← Array.index_usize h j
    let i ← Array.index_usize w j
    let i1 ← round.hinted p b i
    let a ← Array.update w1 j i1
    ok (cont (iter1, a))

/-- [mldsa::round::use_hints]: loop 0:
    Source: 'common/mldsa/src/round.rs' -/
@[rust_loop]
def _root_.mldsa.round.use_hints_loop
  (iter : core.ops.range.Range Std.Usize) (h : Array Bool 256#usize)
  (w : Array Std.U32 256#usize) (p : params.Params)
  (w1 : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, w11) => round.use_hints_loop.body h w p iter1 w11)
    (iter, w1)

/-- [mldsa::round::use_hints]:
    Source: 'common/mldsa/src/round.rs' -/
def _root_.mldsa.round.use_hints
  (set : params.Set) (h : Array Bool 256#usize) (w : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let p ← params.Set.params set
  let w1 := Array.repeat 256#usize 0#u32
  round.use_hints_loop { start := 0#usize, «end» := 256#usize } h w p w1

end mldsa
