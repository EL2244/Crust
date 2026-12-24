-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Digest.Types
import Rust.Digest.Ext
import Rust.Digest.Funs.Digest
import Rust.Digest.Funs.Digits
import Rust.Digest.Funs.Matrix
import Rust.Digest.Funs.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

variable [X : Ext]

/-- [aggregate_digest::trapdoor::LAMBDA]
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.trapdoor.LAMBDA : Result Std.U64 := do let i ← ring.P
                                                                   i / 1655#u64

/-- [aggregate_digest::trapdoor::MAX_SIGNATURES]
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_digest.trapdoor.MAX_SIGNATURES : Std.Usize := 4096#usize

/-- [aggregate_digest::trapdoor::bit]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.bit (coins : Slice Std.U8) (i : Std.Usize) : Result Std.U64 := do
  let i1 ← i / 8#usize
  let i2 ← Slice.index_usize coins i1
  let i3 ← i % 8#usize
  let i4 ← i2 >>> i3
  let i5 ← lift (UScalar.cast .U64 i4)
  i5 % 2#u64

/-- [aggregate_digest::trapdoor::binomial]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.binomial_loop.body
  (coins : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← trapdoor.bit coins i1
    let i3 ← ring.add x i2
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← trapdoor.bit coins i5
    let x1 ← ring.sub i3 i6
    ok (cont (iter1, x1))

/-- [aggregate_digest::trapdoor::binomial]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.binomial_loop
  (iter : core.ops.range.Range Std.Usize) (coins : Slice Std.U8) (x : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => trapdoor.binomial_loop.body coins iter1 x1)
    (iter, x)

/-- [aggregate_digest::trapdoor::binomial]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.binomial
  (eta : Std.Usize) (coins : Slice Std.U8) (first : Std.Usize) :
  Result Std.U64
  := do
  let i ← first + eta
  trapdoor.binomial_loop { start := first, «end» := i } coins 0#u64

/-- [aggregate_digest::trapdoor::small]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.small_loop.body
  (eta : Std.Usize) (coins : Slice Std.U8) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (f : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some u =>
    let i ← 256#usize * n
    let i1 ← i + u
    let i2 ← eta * i1
    let i3 ← trapdoor.binomial eta coins i2
    let a ← Array.update f u i3
    ok (cont (iter1, a))

/-- [aggregate_digest::trapdoor::small]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.small_loop
  (iter : core.ops.range.Range Std.Usize) (eta : Std.Usize)
  (coins : Slice Std.U8) (n : Std.Usize) (f : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, f1) => trapdoor.small_loop.body eta coins n iter1 f1)
    (iter, f)

/-- [aggregate_digest::trapdoor::small]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.small
  (eta : Std.Usize) (coins : Slice Std.U8) (n : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  let f := Array.repeat 256#usize 0#u64
  trapdoor.small_loop { start := 0#usize, «end» := 256#usize } eta coins n f

/-- [aggregate_digest::trapdoor::is_error]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.is_error_loop.body
  (f : Array Std.U64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some u =>
    let i ← Array.index_usize f u
    if i > 6#u64
    then
      let i1 ← Array.index_usize f u
      let i2 ← ring.P
      let i3 ← i2 - 6#u64
      if i1 < i3
      then ok (cont (iter1, false))
      else ok (cont (iter1, good))
    else ok (cont (iter1, good))

/-- [aggregate_digest::trapdoor::is_error]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.is_error_loop
  (iter : core.ops.range.Range Std.Usize) (f : Array Std.U64 256#usize)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => trapdoor.is_error_loop.body f iter1 good1)
    (iter, good)

/-- [aggregate_digest::trapdoor::is_error]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[reducible]
def _root_.aggregate_digest.trapdoor.is_error (f : Array Std.U64 256#usize) : Result Bool := do
  trapdoor.is_error_loop { start := 0#usize, «end» := 256#usize } f true

/-- [aggregate_digest::trapdoor::half]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.half (i : Std.Usize) : Result Std.U16 := do
  let i1 ← Array.index_usize digits.BOUND i
  let i2 ← Array.index_usize digits.BOUND i
  let i3 ← i2 / 2#u16
  i1 - i3

/-- [aggregate_digest::trapdoor::middle]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.middle_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 11#usize)) (Array (Array Std.U16 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← trapdoor.half i
    let a := Array.repeat 256#usize i1
    let a1 ← Array.update x i a
    ok (cont (iter1, a1))

/-- [aggregate_digest::trapdoor::middle]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.middle_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, x1) => trapdoor.middle_loop.body iter1 x1)
    (iter, x)

/-- [aggregate_digest::trapdoor::middle]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.middle : Result (Array (Array Std.U16 256#usize) 11#usize) := do
  let a := Array.repeat 256#usize 0#u16
  let x := Array.repeat 11#usize a
  trapdoor.middle_loop { start := 0#usize, «end» := 11#usize } x

/-- [aggregate_digest::trapdoor::centred]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.centred_loop.body
  (d : digest.Digest) (e : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (f : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some u =>
    let i ← digest.Digest.value d e u
    let i1 ← digest.REMAINDER / 2#u64
    let i2 ← ring.add i i1
    let a ← Array.update f u i2
    ok (cont (iter1, a))

/-- [aggregate_digest::trapdoor::centred]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.centred_loop
  (iter : core.ops.range.Range Std.Usize) (d : digest.Digest) (e : Std.Usize)
  (f : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, f1) => trapdoor.centred_loop.body d e iter1 f1)
    (iter, f)

/-- [aggregate_digest::trapdoor::centred]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.centred
  (d : digest.Digest) (centre : digest.Sum) (e : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  let f := Array.repeat 256#usize 0#u64
  let f1 ← trapdoor.centred_loop { start := 0#usize, «end» := 256#usize } d e f
  let f2 ← ring.ntt f1
  let a ← Array.index_usize centre.transforms e
  ring.take_from f2 a

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::from_coins]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.from_coins_loop.body
  (coins : Array Std.U8 2048#usize) (iter : core.ops.range.Range Std.Usize)
  (transforms : Array (Array Std.U64 256#usize) 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    256#usize) 32#usize)) (Array (Array Std.U64 256#usize) 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done transforms)
  | some i =>
    let s ← lift (Array.to_slice coins)
    let a ← trapdoor.small 1#usize s i
    let a1 ← ring.transform a
    let a2 ← Array.update transforms i a1
    ok (cont (iter1, a2))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::from_coins]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.from_coins_loop
  (iter : core.ops.range.Range Std.Usize) (coins : Array Std.U8 2048#usize)
  (transforms : Array (Array Std.U64 256#usize) 32#usize) :
  Result (Array (Array Std.U64 256#usize) 32#usize)
  := do
  loop
    (fun (iter1, transforms1) => trapdoor.Trapdoor.from_coins_loop.body coins
      iter1 transforms1)
    (iter, transforms)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::from_coins]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.Trapdoor.from_coins
  (coins : Array Std.U8 2048#usize) : Result trapdoor.Trapdoor := do
  let a := Array.repeat 256#usize 0#u64
  let a1 := Array.repeat 32#usize a
  let transforms ←
    trapdoor.Trapdoor.from_coins_loop { start := 0#usize, «end» := 32#usize }
      coins a1
  ok { transforms }

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::image]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.image_loop.body
  (self : trapdoor.Trapdoor) (m : matrix.KeyMatrix) (r : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (f : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some t =>
    let i ← 16#usize * r
    let i1 ← i + t
    let a ← Array.index_usize self.transforms i1
    let i2 ← 2#usize * t
    let i3 ← i2 + c
    let a1 ← Array.index_usize m.entries i3
    let a2 ← ring.transform a1
    let f1 ← ring.add_product f a a2
    ok (cont (iter1, f1))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::image]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.image_loop
  (iter : core.ops.range.Range Std.Usize) (self : trapdoor.Trapdoor)
  (m : matrix.KeyMatrix) (r : Std.Usize) (c : Std.Usize)
  (f : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, f1) => trapdoor.Trapdoor.image_loop.body self m r c iter1 f1)
    (iter, f)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::image]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.Trapdoor.image
  (self : trapdoor.Trapdoor) (m : matrix.KeyMatrix) (r : Std.Usize)
  (c : Std.Usize) (marked : Bool) :
  Result (Array Std.U64 256#usize)
  := do
  let f := Array.repeat 256#usize 0#u64
  let f1 ←
    trapdoor.Trapdoor.image_loop { start := 0#usize, «end» := 16#usize } self m
      r c f
  let f2 ← ring.intt f1
  if marked
  then
    if r = c
    then
      let i ← Array.index_usize f2 0#usize
      let i1 ← trapdoor.LAMBDA
      let i2 ← ring.add i i1
      Array.update f2 0#usize i2
    else ok f2
  else ok f2

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::encrypt]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.encrypt_loop.body
  (self : trapdoor.Trapdoor) (coins : Array Std.U8 1536#usize) (marked : Bool)
  (iter : core.ops.range.Range Std.Usize) (m : matrix.KeyMatrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × matrix.KeyMatrix)
    matrix.KeyMatrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let i1 ← i / 2#usize
    let i2 ← i % 2#usize
    let f ← trapdoor.Trapdoor.image self m i1 i2 marked
    let s ← lift (Array.to_slice coins)
    let a ← trapdoor.small 6#usize s i
    let f1 ← ring.add_to f a
    let i3 ← 32#usize + i
    let a1 ← Array.update m.entries i3 f1
    ok (cont (iter1, { entries := a1 }))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::encrypt]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (self : trapdoor.Trapdoor)
  (m : matrix.KeyMatrix) (coins : Array Std.U8 1536#usize) (marked : Bool) :
  Result matrix.KeyMatrix
  := do
  loop
    (fun (iter1, m1) => trapdoor.Trapdoor.encrypt_loop.body self coins marked
      iter1 m1)
    (iter, m)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::encrypt]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[reducible]
def _root_.aggregate_digest.trapdoor.Trapdoor.encrypt
  (self : trapdoor.Trapdoor) (m : matrix.KeyMatrix)
  (coins : Array Std.U8 1536#usize) (marked : Bool) :
  Result matrix.KeyMatrix
  := do
  trapdoor.Trapdoor.encrypt_loop { start := 0#usize, «end» := 4#usize } self m
    coins marked

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::fits]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.fits_loop.body
  (self : trapdoor.Trapdoor) (m : matrix.KeyMatrix) (marked : Bool)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ← 32#usize + i
    let f ← Array.index_usize m.entries i1
    let i2 ← i / 2#usize
    let i3 ← i % 2#usize
    let a ← trapdoor.Trapdoor.image self m i2 i3 marked
    let f1 ← ring.take_from f a
    let b ← trapdoor.is_error f1
    if b
    then ok (cont (iter1, good))
    else ok (cont (iter1, false))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::fits]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.fits_loop
  (iter : core.ops.range.Range Std.Usize) (self : trapdoor.Trapdoor)
  (m : matrix.KeyMatrix) (marked : Bool) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => trapdoor.Trapdoor.fits_loop.body self m marked iter1
      good1)
    (iter, good)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::fits]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[reducible]
def _root_.aggregate_digest.trapdoor.Trapdoor.fits
  (self : trapdoor.Trapdoor) (m : matrix.KeyMatrix) (marked : Bool) :
  Result Bool
  := do
  trapdoor.Trapdoor.fits_loop { start := 0#usize, «end» := 4#usize } self m
    marked true

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::phase]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.phase_loop.body
  (self : trapdoor.Trapdoor) (d : digest.Digest) (centre : digest.Sum)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (mask : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some t =>
    let i1 ← i % 6#usize
    let i2 ← 16#usize * i1
    let i3 ← i2 + t
    let upper ← trapdoor.centred d centre i3
    let i4 ← i / 6#usize
    let i5 ← 16#usize * i4
    let i6 ← i5 + t
    let a ← Array.index_usize self.transforms i6
    let mask1 ← ring.add_product mask a upper
    ok (cont (iter1, mask1))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::phase]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.phase_loop
  (iter : core.ops.range.Range Std.Usize) (self : trapdoor.Trapdoor)
  (d : digest.Digest) (centre : digest.Sum) (i : Std.Usize)
  (mask : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, mask1) => trapdoor.Trapdoor.phase_loop.body self d centre i
      iter1 mask1)
    (iter, mask)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::phase]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.Trapdoor.phase
  (self : trapdoor.Trapdoor) (d : digest.Digest) (centre : digest.Sum)
  (i : Std.Usize) :
  Result (Array Std.U64 256#usize)
  := do
  let mask := Array.repeat 256#usize 0#u64
  let mask1 ←
    trapdoor.Trapdoor.phase_loop { start := 0#usize, «end» := 16#usize } self d
      centre i mask
  let i1 ← 96#usize + i
  let f ← trapdoor.centred d centre i1
  let f1 ← ring.take_from f mask1
  ring.intt f1

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::decode]: loop body 1:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.decode_loop0_loop0.body
  (i : Std.Usize) (phase : Array Std.U64 256#usize) (offset : Std.U64)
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
    let i1 ← Array.index_usize phase u
    let i2 ← ring.add i1 offset
    let i3 ← trapdoor.LAMBDA
    let i4 ← i2 / i3
    let (a, index_mut_back) ← Array.index_mut_usize x i
    let i5 ← lift (UScalar.cast .U16 i4)
    let a1 ← Array.update a u i5
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::decode]: loop 1:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.decode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) (i : Std.Usize)
  (phase : Array Std.U64 256#usize) (offset : Std.U64) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, x1) => trapdoor.Trapdoor.decode_loop0_loop0.body i phase
      offset iter1 x1)
    (iter, x)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::decode]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.decode_loop0.body
  (self : trapdoor.Trapdoor) (d : digest.Digest) (centre : digest.Sum)
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 11#usize)) (Array (Array Std.U16 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let phase ← trapdoor.Trapdoor.phase self d centre i
    let i1 ← trapdoor.half i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← trapdoor.LAMBDA
    let i4 ← i3 * i2
    let i5 ← trapdoor.LAMBDA
    let i6 ← i5 / 2#u64
    let offset ← i4 + i6
    let x1 ←
      trapdoor.Trapdoor.decode_loop0_loop0
        { start := 0#usize, «end» := 256#usize } x i phase offset
    ok (cont (iter1, x1))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::decode]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (self : trapdoor.Trapdoor)
  (d : digest.Digest) (centre : digest.Sum)
  (x : Array (Array Std.U16 256#usize) 11#usize) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, x1) => trapdoor.Trapdoor.decode_loop0.body self d centre iter1
      x1)
    (iter, x)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::decode]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.Trapdoor.decode
  (self : trapdoor.Trapdoor) (sum : matrix.KeyMatrix) (d : digest.Digest) :
  Result (Array (Array Std.U16 256#usize) 11#usize)
  := do
  let centre ← digest.Sum.zero
  let a ← trapdoor.middle
  let centre1 ← digest.Sum.add centre sum a
  let a1 := Array.repeat 256#usize 0#u16
  let x := Array.repeat 11#usize a1
  trapdoor.Trapdoor.decode_loop0 { start := 0#usize, «end» := 11#usize } self d
    centre1 x

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::extract]: loop body 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop_body]
def _root_.aggregate_digest.trapdoor.Trapdoor.extract_loop.body
  (self : trapdoor.Trapdoor) (matrices : Slice matrix.KeyMatrix)
  (marked : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : matrix.KeyMatrix) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × matrix.KeyMatrix ×
    Bool) (matrix.KeyMatrix × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, good))
  | some j =>
    let km ← Slice.index_usize matrices j
    let b ← trapdoor.Trapdoor.fits self km (j = marked)
    let good1 ← if b
                then ok good
                else ok false
    let km1 ← Slice.index_usize matrices j
    let sum1 ← matrix.KeyMatrix.add sum km1
    ok (cont (iter1, sum1, good1))

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::extract]: loop 0:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
@[rust_loop]
def _root_.aggregate_digest.trapdoor.Trapdoor.extract_loop
  (iter : core.ops.range.Range Std.Usize) (self : trapdoor.Trapdoor)
  (matrices : Slice matrix.KeyMatrix) (marked : Std.Usize)
  (sum : matrix.KeyMatrix) (good : Bool) :
  Result (matrix.KeyMatrix × Bool)
  := do
  loop
    (fun (iter1, sum1, good1) => trapdoor.Trapdoor.extract_loop.body self
      matrices marked iter1 sum1 good1)
    (iter, sum, good)

/-- [aggregate_digest::trapdoor::{aggregate_digest::trapdoor::Trapdoor}::extract]:
    Source: 'aggregate/digest/src/trapdoor.rs' -/
def _root_.aggregate_digest.trapdoor.Trapdoor.extract
  (self : trapdoor.Trapdoor) (matrices : Slice matrix.KeyMatrix)
  (marked : Std.Usize) (d : digest.Digest) :
  Result (Option (Array (Array Std.U16 256#usize) 11#usize))
  := do
  let i := Slice.len matrices
  if i > trapdoor.MAX_SIGNATURES
  then ok none
  else
    let i1 := Slice.len matrices
    if marked >= i1
    then ok none
    else
      let sum ← matrix.KeyMatrix.zero
      let i2 := Slice.len matrices
      let (sum1, good) ←
        trapdoor.Trapdoor.extract_loop { start := 0#usize, «end» := i2 } self
          matrices marked sum true
      if good
      then let a ← trapdoor.Trapdoor.decode self sum1 d
           ok (some a)
      else ok none

end aggregate_digest
