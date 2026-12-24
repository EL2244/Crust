-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Digest.Types
import Rust.Digest.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

variable [X : Ext]

/-- [aggregate_digest::digits::code]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.code (z : Std.U64) : Result Std.U64 := do
  if z < 524288#u64
  then ok z
  else let i ← z - 523895#u64
       i + 524288#u64

/-- [aggregate_digest::digits::uncode]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.uncode (y : Std.U64) : Result Std.U64 := do
  let i ← y % 524288#u64
  let i1 ← y / 524288#u64
  let i2 ← 523895#u64 * i1
  i + i2

/-- [aggregate_digest::digits::BOUND]
    Source: 'aggregate/digest/src/digits.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.digits.BOUND : Array Std.U16 11#usize :=
  Array.make 11#usize [
    1654#u16, 1654#u16, 1654#u16, 1654#u16, 1654#u16, 1022#u16, 1022#u16,
    1022#u16, 1022#u16, 1022#u16, 255#u16
    ]

/-- [aggregate_digest::digits::in_range]: loop body 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.in_range_loop0_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some u =>
    let a ← Array.index_usize x i
    let i1 ← Array.index_usize a u
    let i2 ← Array.index_usize digits.BOUND i
    if i1 > i2
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [aggregate_digest::digits::in_range]: loop 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.in_range_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) (good : Bool) (i : Std.Usize)
  :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => digits.in_range_loop0_loop0.body x i iter1 good1)
    (iter, good)

/-- [aggregate_digest::digits::in_range]: loop body 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.in_range_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let good1 ←
      digits.in_range_loop0_loop0 { start := 0#usize, «end» := 256#usize } x
        good i
    ok (cont (iter1, good1))

/-- [aggregate_digest::digits::in_range]: loop 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.in_range_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => digits.in_range_loop0.body x iter1 good1)
    (iter, good)

/-- [aggregate_digest::digits::in_range]:
    Source: 'aggregate/digest/src/digits.rs' -/
@[reducible]
def _root_.aggregate_digest.digits.in_range
  (x : Array (Array Std.U16 256#usize) 11#usize) : Result Bool := do
  digits.in_range_loop0 { start := 0#usize, «end» := 11#usize } x true

/-- [aggregate_digest::digits::Z_MAX]
    Source: 'aggregate/digest/src/digits.rs' -/
@[global_simps, irreducible] def _root_.aggregate_digest.digits.Z_MAX : Std.U32 := 524091#u32

/-- [aggregate_digest::digits::SET]
    Source: 'aggregate/digest/src/digits.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.digits.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [aggregate_digest::digits::last_digit]: loop body 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.last_digit_loop.body
  (h : Array (Array Bool 256#usize) 6#usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let a ← Array.index_usize h k
    let b ← Array.index_usize a u
    if b
    then let i ← 1#u16 <<< k
         let x1 ← x + i
         ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [aggregate_digest::digits::last_digit]: loop 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.last_digit_loop
  (iter : core.ops.range.Range Std.Usize)
  (h : Array (Array Bool 256#usize) 6#usize) (u : Std.Usize) (x : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, x1) => digits.last_digit_loop.body h u iter1 x1)
    (iter, x)

/-- [aggregate_digest::digits::last_digit]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.last_digit
  (h : Array (Array Bool 256#usize) 6#usize) (c : Array Std.U32 256#usize)
  (u : Std.Usize) :
  Result Std.U16
  := do
  let x ←
    digits.last_digit_loop { start := 0#usize, «end» := 6#usize } h u 0#u16
  let i ← Array.index_usize c u
  let x1 ← if i = 1#u32
           then x + 64#u16
           else ok x
  let i1 ← Array.index_usize c u
  let i2 ← mldsa.ring.Q - 1#u32
  if i1 = i2
  then x1 + 128#u16
  else ok x1

/-- [aggregate_digest::digits::digits_of]: loop body 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.digits_of_loop0_loop0.body
  (z : Array (Array Std.U32 256#usize) 5#usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 11#usize)) (Array (Array Std.U16 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let a ← Array.index_usize z m
    let i ← Array.index_usize a u
    let i1 ← mldsa.ring.add i digits.Z_MAX
    let i2 ← lift (UScalar.cast .U64 i1)
    let y ← digits.code i2
    let i3 ← y % 1024#u64
    let i4 ← y / 524288#u64
    let i5 ← 631#u64 * i4
    let i6 ← i3 + i5
    let (a1, index_mut_back) ← Array.index_mut_usize x m
    let i7 ← lift (UScalar.cast .U16 i6)
    let a2 ← Array.update a1 u i7
    let i8 ← y / 1024#u64
    let i9 ← i8 % 512#u64
    let i10 ← y / 524288#u64
    let i11 ← 511#u64 * i10
    let i12 ← i9 + i11
    let i13 ← 5#usize + m
    let x1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize x1 i13
    let i14 ← lift (UScalar.cast .U16 i12)
    let a4 ← Array.update a3 u i14
    let a5 := index_mut_back1 a4
    ok (cont (iter1, a5))

/-- [aggregate_digest::digits::digits_of]: loop 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.digits_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) (u : Std.Usize) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, x1) => digits.digits_of_loop0_loop0.body z u iter1 x1)
    (iter, x)

/-- [aggregate_digest::digits::digits_of]: loop body 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.digits_of_loop0.body
  (z : Array (Array Std.U32 256#usize) 5#usize)
  (h : Array (Array Bool 256#usize) 6#usize) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 11#usize)) (Array (Array Std.U16 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some u =>
    let x1 ←
      digits.digits_of_loop0_loop0 { start := 0#usize, «end» := 5#usize } z x u
    let i ← digits.last_digit h c u
    let (a, index_mut_back) ← Array.index_mut_usize x1 10#usize
    let a1 ← Array.update a u i
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [aggregate_digest::digits::digits_of]: loop 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.digits_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize)
  (h : Array (Array Bool 256#usize) 6#usize) (c : Array Std.U32 256#usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, x1) => digits.digits_of_loop0.body z h c iter1 x1)
    (iter, x)

/-- [aggregate_digest::digits::digits_of]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.digits_of
  (z : Array (Array Std.U32 256#usize) 5#usize)
  (h : Array (Array Bool 256#usize) 6#usize) (c : Array Std.U32 256#usize) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  let a := Array.repeat 256#usize 0#u16
  let x := Array.repeat 11#usize a
  digits.digits_of_loop0 { start := 0#usize, «end» := 256#usize } z h c x

/-- [aggregate_digest::digits::pack]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.pack
  (sig : Slice Std.U8) :
  Result (Option (Array (Array Std.U16 256#usize) 11#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize false
  let h := Array.repeat 6#usize a1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut z)
  let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut h)
  let (b, s2, s3) ← mldsa.encode.sig_decode digits.SET sig s s1
  if b
  then
    let z1 := to_slice_mut_back s2
    let s4 ← lift (Array.to_slice z1)
    let i ← mldsa.ring.vector_norm s4 5#usize
    if i > digits.Z_MAX
    then ok none
    else
      let (c, found) ← mldsa.sample.try_challenge digits.SET sig
      if found
      then
        let h1 := to_slice_mut_back1 s3
        let a2 ← digits.digits_of z1 h1 c
        ok (some a2)
      else ok none
  else ok none

/-- [aggregate_digest::digits::response_of]: loop body 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.response_of_loop0_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some u =>
    let a ← Array.index_usize x m
    let i ← Array.index_usize a u
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← 5#usize + m
    let a1 ← Array.index_usize x i2
    let i3 ← Array.index_usize a1 u
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← 1024#u32 * i4
    let i6 ← i1 + i5
    let i7 ← mldsa.ring.sub i6 digits.Z_MAX
    let (a2, index_mut_back) ← Array.index_mut_usize z m
    let a3 ← Array.update a2 u i7
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [aggregate_digest::digits::response_of]: loop 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.response_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) (m : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => digits.response_of_loop0_loop0.body x m iter1 z1)
    (iter, z)

/-- [aggregate_digest::digits::response_of]: loop body 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.response_of_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some m =>
    let z1 ←
      digits.response_of_loop0_loop0 { start := 0#usize, «end» := 256#usize } x
        z m
    ok (cont (iter1, z1))

/-- [aggregate_digest::digits::response_of]: loop 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.response_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => digits.response_of_loop0.body x iter1 z1)
    (iter, z)

/-- [aggregate_digest::digits::response_of]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.response_of
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  digits.response_of_loop0 { start := 0#usize, «end» := 5#usize } x z

/-- [aggregate_digest::digits::hint_of]: loop body 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.hint_of_loop0_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (h : Array (Array Bool 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Bool
    256#usize) 6#usize)) (Array (Array Bool 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some u =>
    let a ← Array.index_usize x 10#usize
    let i ← Array.index_usize a u
    let i1 ← i >>> k
    let i2 ← i1 % 2#u16
    let (a1, index_mut_back) ← Array.index_mut_usize h k
    let a2 ← Array.update a1 u (i2 = 1#u16)
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [aggregate_digest::digits::hint_of]: loop 1:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.hint_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (h : Array (Array Bool 256#usize) 6#usize) (k : Std.Usize) :
  Result (Array (Array Bool 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, h1) => digits.hint_of_loop0_loop0.body x k iter1 h1)
    (iter, h)

/-- [aggregate_digest::digits::hint_of]: loop body 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.hint_of_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (h : Array (Array Bool 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Bool
    256#usize) 6#usize)) (Array (Array Bool 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some k =>
    let h1 ←
      digits.hint_of_loop0_loop0 { start := 0#usize, «end» := 256#usize } x h k
    ok (cont (iter1, h1))

/-- [aggregate_digest::digits::hint_of]: loop 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.hint_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (h : Array (Array Bool 256#usize) 6#usize) :
  Result (Array (Array Bool 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, h1) => digits.hint_of_loop0.body x iter1 h1)
    (iter, h)

/-- [aggregate_digest::digits::hint_of]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.hint_of
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array (Array Bool 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize false
  let h := Array.repeat 6#usize a
  digits.hint_of_loop0 { start := 0#usize, «end» := 6#usize } x h

/-- [aggregate_digest::digits::challenge_of]: loop body 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digits.challenge_of_loop.body
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some u =>
    let a ← Array.index_usize x 10#usize
    let i ← Array.index_usize a u
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 / 64#u32
    let i3 ← i2 % 2#u32
    let a1 ← Array.index_usize x 10#usize
    let i4 ← Array.index_usize a1 u
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← i5 / 128#u32
    let i7 ← i6 % 2#u32
    let i8 ← mldsa.ring.sub i3 i7
    let a2 ← Array.update c u i8
    ok (cont (iter1, a2))

/-- [aggregate_digest::digits::challenge_of]: loop 0:
    Source: 'aggregate/digest/src/digits.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digits.challenge_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) (c : Array Std.U32 256#usize)
  :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, c1) => digits.challenge_of_loop.body x iter1 c1)
    (iter, c)

/-- [aggregate_digest::digits::challenge_of]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.challenge_of
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let c := Array.repeat 256#usize 0#u32
  digits.challenge_of_loop { start := 0#usize, «end» := 256#usize } x c

/-- [aggregate_digest::digits::assemble]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.assemble
  (key : mldsa.verify.PublicKey) (formatted : Slice Std.U8)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Option (Array Std.U8 3309#usize))
  := do
  let z ← digits.response_of x
  let h ← digits.hint_of x
  let a := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 6#usize a
  let a1 ← digits.challenge_of x
  let s ← lift (Array.to_slice z)
  let s1 ← lift (Array.to_slice h)
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut w1)
  let s3 ← mldsa.verify.PublicKey.recompute_for key a1 s s1 s2
  let a2 ← mldsa.hash.mu_internal key.tr formatted
  let w11 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice w11)
  let c_tilde ← mldsa.hash.commitment_hash digits.SET a2 s4
  let sig := Array.repeat 3309#usize 0#u8
  let s5 ← lift (Array.to_slice c_tilde)
  let s6 ← lift (Array.to_slice z)
  let s7 ← lift (Array.to_slice h)
  let (s8, to_slice_mut_back1) ← lift (Array.to_slice_mut sig)
  let (b, s9) ← mldsa.encode.sig_encode digits.SET s5 s6 s7 s8
  if b
  then let sig1 := to_slice_mut_back1 s9
       ok (some sig1)
  else ok none

/-- [aggregate_digest::digits::unpack]:
    Source: 'aggregate/digest/src/digits.rs' -/
def _root_.aggregate_digest.digits.unpack
  (pk : Slice Std.U8) (formatted : Slice Std.U8)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Option (Array Std.U8 3309#usize))
  := do
  let b ← digits.in_range x
  if b
  then
    let o ← mldsa.verify.PublicKey.expand digits.SET pk
    match o with
    | none => ok none
    | some key => digits.assemble key formatted x
  else ok none

end aggregate_digest
