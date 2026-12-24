-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Digest.Types
import Rust.Digest.Ext
import Rust.Digest.Funs.Digits
import Rust.Digest.Funs.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

variable [X : Ext]

/-- [aggregate_digest::digest::ENTRIES]
    Source: 'aggregate/digest/src/digest.rs' -/
@[global_simps, irreducible] def _root_.aggregate_digest.digest.ENTRIES : Std.Usize := 107#usize

/-- [aggregate_digest::digest::WORDS]
    Source: 'aggregate/digest/src/digest.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.digest.WORDS : Result Std.Usize := 96#usize * digest.ENTRIES

/-- [aggregate_digest::digest::DIGEST_BYTES]
    Source: 'aggregate/digest/src/digest.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.digest.DIGEST_BYTES : Result Std.Usize := do
  let i ← digest.WORDS
  8#usize * i

/-- [aggregate_digest::digest::REMAINDER]
    Source: 'aggregate/digest/src/digest.rs' -/
@[global_simps, irreducible] def _root_.aggregate_digest.digest.REMAINDER : Std.U64 := 4195894#u64

/-- [aggregate_digest::digest::OMEGA]
    Source: 'aggregate/digest/src/digest.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.digest.OMEGA : Result Std.U64 := 64#u64 * 1048183#u64

/-- [aggregate_digest::digest::place]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.place (e : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  if e < 96#usize
  then let i ← e % 16#usize
       let i1 ← e / 16#usize
       ok (i, i1)
  else
    let i ← e - 96#usize
    let i1 ← i / 6#usize
    let i2 ← 16#usize + i1
    let i3 ← e - 96#usize
    let i4 ← i3 % 6#usize
    ok (i2, i4)

/-- [aggregate_digest::digest::transform_digits]: loop body 1:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.transform_digits_loop0_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    256#usize) 11#usize)) (Array (Array Std.U64 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some u =>
    let a ← Array.index_usize x i
    let i1 ← Array.index_usize a u
    let (a1, index_mut_back) ← Array.index_mut_usize y i
    let i2 ← lift (UScalar.cast .U64 i1)
    let a2 ← Array.update a1 u i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [aggregate_digest::digest::transform_digits]: loop 1:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.transform_digits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (y : Array (Array Std.U64 256#usize) 11#usize) (i : Std.Usize) :
  Result (Array (Array Std.U64 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, y1) => digest.transform_digits_loop0_loop0.body x i iter1 y1)
    (iter, y)

/-- [aggregate_digest::digest::transform_digits]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.transform_digits_loop0.body
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    256#usize) 11#usize)) (Array (Array Std.U64 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let y1 ←
      digest.transform_digits_loop0_loop0
        { start := 0#usize, «end» := 256#usize } x y i
    let (a, index_mut_back) ← Array.index_mut_usize y1 i
    let a1 ← ring.ntt a
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [aggregate_digest::digest::transform_digits]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.transform_digits_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize)
  (y : Array (Array Std.U64 256#usize) 11#usize) :
  Result (Array (Array Std.U64 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, y1) => digest.transform_digits_loop0.body x iter1 y1)
    (iter, y)

/-- [aggregate_digest::digest::transform_digits]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.transform_digits
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array (Array Std.U64 256#usize) 11#usize)
  := do
  let a := Array.repeat 256#usize 0#u64
  let y := Array.repeat 11#usize a
  digest.transform_digits_loop0 { start := 0#usize, «end» := 11#usize } x y

/-- [aggregate_digest::digest::transform_matrix]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.transform_matrix_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 256#usize) 36#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    256#usize) 36#usize)) (Array (Array Std.U64 256#usize) 36#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize y i
    let a1 ← ring.ntt a
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [aggregate_digest::digest::transform_matrix]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.transform_matrix_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U64 256#usize) 36#usize) :
  Result (Array (Array Std.U64 256#usize) 36#usize)
  := do
  loop
    (fun (iter1, y1) => digest.transform_matrix_loop.body iter1 y1)
    (iter, y)

/-- [aggregate_digest::digest::transform_matrix]:
    Source: 'aggregate/digest/src/digest.rs' -/
@[reducible]
def _root_.aggregate_digest.digest.transform_matrix
  (m : matrix.KeyMatrix) :
  Result (Array (Array Std.U64 256#usize) 36#usize)
  := do
  digest.transform_matrix_loop { start := 0#usize, «end» := 36#usize }
    m.entries

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::zero]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Sum.zero : Result digest.Sum := do
  let a := Array.repeat 256#usize 0#u64
  let a1 := Array.repeat 107#usize a
  ok { transforms := a1 }

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::add]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Sum.add_loop.body
  (m : Array (Array Std.U64 256#usize) 36#usize)
  (x : Array (Array Std.U64 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (self : digest.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × digest.Sum)
    digest.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some e =>
    let (t, g) ← digest.place e
    let (a, index_mut_back) ← Array.index_mut_usize self.transforms e
    let i ← 2#usize * t
    let a1 ← Array.index_usize m i
    let a2 ← Array.index_usize x g
    let a3 ← ring.add_product a a1 a2
    if g < 5#usize
    then
      let a4 := index_mut_back a3
      let (a5, index_mut_back1) ← Array.index_mut_usize a4 e
      let i1 ← 2#usize * t
      let i2 ← i1 + 1#usize
      let a6 ← Array.index_usize m i2
      let i3 ← 6#usize + g
      let a7 ← Array.index_usize x i3
      let a8 ← ring.add_product a5 a6 a7
      let a9 := index_mut_back1 a8
      ok (cont (iter1, { transforms := a9 }))
    else let a4 := index_mut_back a3
         ok (cont (iter1, { transforms := a4 }))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::add]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Sum.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : digest.Sum)
  (m : Array (Array Std.U64 256#usize) 36#usize)
  (x : Array (Array Std.U64 256#usize) 11#usize) :
  Result digest.Sum
  := do
  loop
    (fun (iter1, self1) => digest.Sum.add_loop.body m x iter1 self1)
    (iter, self)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::add]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Sum.add
  (self : digest.Sum) (m : matrix.KeyMatrix)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result digest.Sum
  := do
  let m1 ← digest.transform_matrix m
  let x1 ← digest.transform_digits x
  digest.Sum.add_loop { start := 0#usize, «end» := digest.ENTRIES } self m1 x1

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::entry]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Sum.entry
  (self : digest.Sum) (e : Std.Usize) : Result (Array Std.U64 256#usize) := do
  let f ← Array.index_usize self.transforms e
  ring.intt f

/-- [aggregate_digest::digest::round_down]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.round_down (x : Std.U64) : Result Std.U64 := do
  let i ← digest.OMEGA
  let i1 ← x % i
  let i2 ← i1 / 64#u64
  let i3 ← digits.code i2
  let i4 ← i3 / 65536#u64
  let i5 ← digest.OMEGA
  let i6 ← x / i5
  let i7 ← digits.code i6
  let i8 ← 16#u64 * i7
  i4 + i8

/-- [aggregate_digest::digest::word]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.word_loop.body
  (f : Array Std.U64 256#usize) (b : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← 16#usize * w
    let i1 ← i + k
    let i2 ← Array.index_usize f i1
    let i3 ← digest.round_down i2
    let i4 ← 4#usize * b
    let i5 ← i3 >>> i4
    let i6 ← i5 % 16#u64
    let i7 ← 4#usize * k
    let i8 ← i6 <<< i7
    let x1 ← x + i8
    ok (cont (iter1, x1))

/-- [aggregate_digest::digest::word]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.word_loop
  (iter : core.ops.range.Range Std.Usize) (f : Array Std.U64 256#usize)
  (b : Std.Usize) (w : Std.Usize) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => digest.word_loop.body f b w iter1 x1)
    (iter, x)

/-- [aggregate_digest::digest::word]:
    Source: 'aggregate/digest/src/digest.rs' -/
@[reducible]
def _root_.aggregate_digest.digest.word
  (f : Array Std.U64 256#usize) (b : Std.Usize) (w : Std.Usize) :
  Result Std.U64
  := do
  digest.word_loop { start := 0#usize, «end» := 16#usize } f b w 0#u64

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::round]: loop body 1:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Sum.round_loop0_loop0.body
  (e : Std.Usize) (f : Array Std.U64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 10272#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    10272#usize)) (Array Std.U64 10272#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← i / 16#usize
    let i2 ← i % 16#usize
    let i3 ← digest.word f i1 i2
    let i4 ← 96#usize * e
    let i5 ← i4 + i
    let a ← Array.update words i5 i3
    ok (cont (iter1, a))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::round]: loop 1:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Sum.round_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 10272#usize)
  (e : Std.Usize) (f : Array Std.U64 256#usize) :
  Result (Array Std.U64 10272#usize)
  := do
  loop
    (fun (iter1, words1) => digest.Sum.round_loop0_loop0.body e f iter1 words1)
    (iter, words)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::round]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Sum.round_loop0.body
  (self : digest.Sum) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 10272#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    10272#usize)) (Array Std.U64 10272#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some e =>
    let f ← digest.Sum.entry self e
    let words1 ←
      digest.Sum.round_loop0_loop0 { start := 0#usize, «end» := 96#usize }
        words e f
    ok (cont (iter1, words1))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::round]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Sum.round_loop0
  (iter : core.ops.range.Range Std.Usize) (self : digest.Sum)
  (words : Array Std.U64 10272#usize) :
  Result (Array Std.U64 10272#usize)
  := do
  loop
    (fun (iter1, words1) => digest.Sum.round_loop0.body self iter1 words1)
    (iter, words)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::round]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Sum.round (self : digest.Sum) : Result digest.Digest := do
  let a := Array.repeat 10272#usize 0#u64
  let words ←
    digest.Sum.round_loop0 { start := 0#usize, «end» := digest.ENTRIES } self a
  ok { words }

/-- [aggregate_digest::digest::round_up]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.round_up (y : Std.U64) : Result Std.U64 := do
  let i ← y % 16#u64
  let i1 ← i * 65536#u64
  let i2 ← digits.uncode i1
  let i3 ← 64#u64 * i2
  let i4 ← y / 16#u64
  let i5 ← digits.uncode i4
  let i6 ← digest.OMEGA
  let i7 ← i6 * i5
  i3 + i7

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::value]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Digest.value_loop.body
  (self : digest.Digest) (e : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (y : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some b =>
    let i ← 96#usize * e
    let i1 ← 16#usize * b
    let i2 ← i + i1
    let i3 ← u / 16#usize
    let i4 ← i2 + i3
    let i5 ← Array.index_usize self.words i4
    let i6 ← u % 16#usize
    let i7 ← 4#usize * i6
    let i8 ← i5 >>> i7
    let i9 ← i8 % 16#u64
    let i10 ← 4#usize * b
    let i11 ← i9 <<< i10
    let y1 ← y + i11
    ok (cont (iter1, y1))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::value]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Digest.value_loop
  (iter : core.ops.range.Range Std.Usize) (self : digest.Digest)
  (e : Std.Usize) (u : Std.Usize) (y : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, y1) => digest.Digest.value_loop.body self e u iter1 y1)
    (iter, y)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::value]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Digest.value
  (self : digest.Digest) (e : Std.Usize) (u : Std.Usize) : Result Std.U64 := do
  let y ←
    digest.Digest.value_loop { start := 0#usize, «end» := 6#usize } self e u
      0#u64
  let i ← digest.round_up y
  let i1 ← ring.P
  i % i1

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::opens]: loop body 1:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Sum.opens_loop0_loop0.body
  (d : digest.Digest) (e : Std.Usize) (f : Array Std.U64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some u =>
    let i ← Array.index_usize f u
    let i1 ← digest.Digest.value d e u
    let i2 ← ring.sub i i1
    if i2 > digest.REMAINDER
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::opens]: loop 1:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Sum.opens_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : digest.Digest) (good : Bool)
  (e : Std.Usize) (f : Array Std.U64 256#usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => digest.Sum.opens_loop0_loop0.body d e f iter1 good1)
    (iter, good)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::opens]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Sum.opens_loop0.body
  (self : digest.Sum) (d : digest.Digest)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some e =>
    let f ← digest.Sum.entry self e
    let good1 ←
      digest.Sum.opens_loop0_loop0 { start := 0#usize, «end» := 256#usize } d
        good e f
    ok (cont (iter1, good1))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::opens]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Sum.opens_loop0
  (iter : core.ops.range.Range Std.Usize) (self : digest.Sum)
  (d : digest.Digest) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => digest.Sum.opens_loop0.body self d iter1 good1)
    (iter, good)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Sum}::opens]:
    Source: 'aggregate/digest/src/digest.rs' -/
@[reducible]
def _root_.aggregate_digest.digest.Sum.opens
  (self : digest.Sum) (d : digest.Digest) : Result Bool := do
  digest.Sum.opens_loop0 { start := 0#usize, «end» := digest.ENTRIES } self d
    true

/-- [aggregate_digest::digest::is_opening]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.is_opening_loop.body
  (matrices : Slice matrix.KeyMatrix)
  (digits1 : Slice (Array (Array Std.U16 256#usize) 11#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : digest.Sum) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × digest.Sum × Bool)
    (digest.Sum × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, good))
  | some j =>
    let a ← Slice.index_usize digits1 j
    let b ← digits.in_range a
    let good1 ← if b
                then ok good
                else ok false
    let km ← Slice.index_usize matrices j
    let a1 ← Slice.index_usize digits1 j
    let sum1 ← digest.Sum.add sum km a1
    ok (cont (iter1, sum1, good1))

/-- [aggregate_digest::digest::is_opening]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.is_opening_loop
  (iter : core.ops.range.Range Std.Usize) (matrices : Slice matrix.KeyMatrix)
  (digits1 : Slice (Array (Array Std.U16 256#usize) 11#usize))
  (sum : digest.Sum) (good : Bool) :
  Result (digest.Sum × Bool)
  := do
  loop
    (fun (iter1, sum1, good1) => digest.is_opening_loop.body matrices digits1
      iter1 sum1 good1)
    (iter, sum, good)

/-- [aggregate_digest::digest::is_opening]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.is_opening
  (matrices : Slice matrix.KeyMatrix)
  (digits1 : Slice (Array (Array Std.U16 256#usize) 11#usize))
  (d : digest.Digest) :
  Result Bool
  := do
  let i := Slice.len matrices
  let i1 := Slice.len digits1
  if i != i1
  then ok false
  else
    let sum ← digest.Sum.zero
    let i2 := Slice.len matrices
    let (sum1, good) ←
      digest.is_opening_loop { start := 0#usize, «end» := i2 } matrices digits1
        sum true
    if good
    then digest.Sum.opens sum1 d
    else ok false

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::to_bytes]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Digest.to_bytes_loop.body
  (self : digest.Digest) (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Array.index_usize self.words i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let y1 ← alloc.vec.Vec.push y i6
    ok (cont (iter1, y1))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::to_bytes]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Digest.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : digest.Digest)
  (y : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, y1) => digest.Digest.to_bytes_loop.body self iter1 y1)
    (iter, y)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::to_bytes]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Digest.to_bytes
  (self : digest.Digest) : Result (alloc.vec.Vec Std.U8) := do
  let i ← digest.DIGEST_BYTES
  digest.Digest.to_bytes_loop { start := 0#usize, «end» := i } self
    (alloc.vec.Vec.new Std.U8)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::from_bytes]: loop body 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.digest.Digest.from_bytes_loop.body
  (y : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 10272#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    10272#usize)) (Array Std.U64 10272#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← Slice.index_usize y i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize words i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update words i6 i8
    ok (cont (iter1, a))

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::from_bytes]: loop 0:
    Source: 'aggregate/digest/src/digest.rs' -/
@[rust_loop]
def _root_.aggregate_digest.digest.Digest.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8)
  (words : Array Std.U64 10272#usize) :
  Result (Array Std.U64 10272#usize)
  := do
  loop
    (fun (iter1, words1) => digest.Digest.from_bytes_loop.body y iter1 words1)
    (iter, words)

/-- [aggregate_digest::digest::{aggregate_digest::digest::Digest}::from_bytes]:
    Source: 'aggregate/digest/src/digest.rs' -/
def _root_.aggregate_digest.digest.Digest.from_bytes
  (y : Slice Std.U8) : Result (Option digest.Digest) := do
  let i := Slice.len y
  let i1 ← digest.DIGEST_BYTES
  if i != i1
  then ok none
  else
    let a := Array.repeat 10272#usize 0#u64
    let i2 ← digest.DIGEST_BYTES
    let words ←
      digest.Digest.from_bytes_loop { start := 0#usize, «end» := i2 } y a
    ok (some { words })

end aggregate_digest
