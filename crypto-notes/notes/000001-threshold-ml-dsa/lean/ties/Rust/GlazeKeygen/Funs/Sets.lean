-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.PingoKeys.Models
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::sets::MOST]
    Source: 'glaze/keygen/src/sets.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.sets.MOST : Std.Usize := 25#usize

/-- [glaze_keygen::sets::pascal]: loop body 1:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.sets.pascal_loop0_loop0.body
  (n : Std.Usize) (c : Array (Array Std.Usize 26#usize) 26#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.Usize 26#usize) 26#usize) × Std.Usize)
    (Array (Array Std.Usize 26#usize) 26#usize))
  := do
  if k <= n
  then
    let i ← n - 1#usize
    let i1 ← k - 1#usize
    let a ← Array.index_usize c i
    let i2 ← Array.index_usize a i1
    let i3 ← n - 1#usize
    let a1 ← Array.index_usize c i3
    let i4 ← Array.index_usize a1 k
    let i5 ← i2 + i4
    let (a2, index_mut_back) ← Array.index_mut_usize c n
    let a3 ← Array.update a2 k i5
    let k1 ← k + 1#usize
    let a4 := index_mut_back a3
    ok (cont (a4, k1))
  else ok (done c)

/-- [glaze_keygen::sets::pascal]: loop 1:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop]
def _root_.glaze_keygen.sets.pascal_loop0_loop0
  (c : Array (Array Std.Usize 26#usize) 26#usize) (n : Std.Usize)
  (k : Std.Usize) :
  Result (Array (Array Std.Usize 26#usize) 26#usize)
  := do
  loop
    (fun (c1, k1) => sets.pascal_loop0_loop0.body n c1 k1)
    (c, k)

/-- [glaze_keygen::sets::pascal]: loop body 0:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.sets.pascal_loop0.body
  (c : Array (Array Std.Usize 26#usize) 26#usize) (n : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.Usize 26#usize) 26#usize) × Std.Usize)
    (Array (Array Std.Usize 26#usize) 26#usize))
  := do
  if n <= sets.MOST
  then
    let (a, index_mut_back) ← Array.index_mut_usize c n
    let a1 ← Array.update a 0#usize 1#usize
    let a2 := index_mut_back a1
    let c1 ← sets.pascal_loop0_loop0 a2 n 1#usize
    let n1 ← n + 1#usize
    ok (cont (c1, n1))
  else ok (done c)

/-- [glaze_keygen::sets::pascal]: loop 0:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop]
def _root_.glaze_keygen.sets.pascal_loop0
  (c : Array (Array Std.Usize 26#usize) 26#usize) (n : Std.Usize) :
  Result (Array (Array Std.Usize 26#usize) 26#usize)
  := do
  loop
    (fun (c1, n1) => sets.pascal_loop0.body c1 n1)
    (c, n)

/-- [glaze_keygen::sets::pascal]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.pascal : Result (Array (Array Std.Usize 26#usize) 26#usize) := do
  let a := Array.repeat 26#usize 0#usize
  let c := Array.repeat 26#usize a
  sets.pascal_loop0 c 0#usize

/-- [glaze_keygen::sets::PASCAL]
    Source: 'glaze/keygen/src/sets.rs' -/
@[global_simps, irreducible]
def _root_.glaze_keygen.sets.PASCAL : Result (Array (Array Std.Usize 26#usize) 26#usize) :=
  sets.pascal

/-- [glaze_keygen::sets::choose]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.choose (n : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let a ← sets.PASCAL
  let a1 ← Array.index_usize a n
  Array.index_usize a1 k

/-- [glaze_keygen::sets::with]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.with (i : Std.Usize) (others : Std.U32) : Result Std.U32 := do
  let i1 ← 1#u32 <<< i
  let i2 ← i1 - 1#u32
  let i3 ← lift (others &&& i2)
  let i4 ← 1#u32 <<< i
  let i5 ← lift (i3 ||| i4)
  let i6 ← others >>> i
  let i7 ← i + 1#usize
  let i8 ← i6 <<< i7
  ok (i5 ||| i8)

/-- [glaze_keygen::sets::grow]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.grow
  (n : Std.Usize) («from» : Std.Usize) (left : Std.Usize) (set : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  if left = 0#usize
  then alloc.vec.Vec.push out set
  else
    let i ← «from» + left
    if i <= n
    then
      let i1 ← «from» + 1#usize
      let i2 ← left - 1#usize
      let i3 ← 1#u32 <<< «from»
      let i4 ← lift (set ||| i3)
      let out1 ← sets.grow n i1 i2 i4 out
      let i5 ← «from» + 1#usize
      sets.grow n i5 left set out1
    else ok out
partial_fixpoint

/-- [glaze_keygen::sets::subsets]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.subsets
  (n : Std.Usize) (count : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i ← sets.choose n count
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  sets.grow n 0#usize count 0#u32 out

/-- [glaze_keygen::sets::size]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.size (set : Std.U32) : Result Std.Usize := do
  let i ← core.num.U32.count_ones set
  ok (UScalar.cast .Usize i)

/-- [glaze_keygen::sets::dealer]: loop body 0:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.sets.dealer_loop0.body
  (n : Std.Usize) (holders : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (place : Std.Usize) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some p =>
    let i ← holders >>> p
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then let left1 ← left - 1#usize
         ok (cont (iter1, place, left1))
    else
      if left > 0#usize
      then
        let i2 ← n - p
        let i3 ← i2 - 1#usize
        let i4 ← left - 1#usize
        let i5 ← sets.choose i3 i4
        let place1 ← place + i5
        ok (cont (iter1, place1, left))
      else ok (cont (iter1, place, left))

/-- [glaze_keygen::sets::dealer]: loop 0:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop]
def _root_.glaze_keygen.sets.dealer_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (holders : Std.U32)
  (place : Std.Usize) (left : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, place1, left1) => sets.dealer_loop0.body n holders iter1
      place1 left1)
    (iter, place, left)

/-- [glaze_keygen::sets::dealer]: loop body 1:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.sets.dealer_loop1.body
  (iter : core.ops.range.Range Std.Usize) (rest : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some _ =>
    let i ← rest - 1#u32
    let rest1 ← lift (rest &&& i)
    ok (cont (iter1, rest1))

/-- [glaze_keygen::sets::dealer]: loop 1:
    Source: 'glaze/keygen/src/sets.rs' -/
@[rust_loop]
def _root_.glaze_keygen.sets.dealer_loop1
  (iter : core.ops.range.Range Std.Usize) (rest : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, rest1) => sets.dealer_loop1.body iter1 rest1)
    (iter, rest)

/-- [glaze_keygen::sets::dealer]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.dealer (n : Std.Usize) (holders : Std.U32) : Result Std.Usize := do
  let m ← sets.size holders
  let place ←
    sets.dealer_loop0 { start := 0#usize, «end» := n } n holders 0#usize m
  let i ← place % m
  let rest ← sets.dealer_loop1 { start := 0#usize, «end» := i } holders
  let i1 ← core.num.U32.trailing_zeros rest
  ok (UScalar.cast .Usize i1)

/-- [glaze_keygen::sets::without]:
    Source: 'glaze/keygen/src/sets.rs' -/
def _root_.glaze_keygen.sets.without (i : Std.Usize) (set : Std.U32) : Result Std.U32 := do
  let i1 ← 1#u32 <<< i
  let i2 ← i1 - 1#u32
  let i3 ← lift (set &&& i2)
  let i4 ← i + 1#usize
  let i5 ← set >>> i4
  let i6 ← i5 <<< i
  ok (i3 ||| i6)

end glaze_keygen
