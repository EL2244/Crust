-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OwnKeys.Types
import Rust.OwnKeys.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

variable [X : Ext]

/-- [own_key_timelock::field::P]
    Source: 'own-key-timelock/src/field.rs' -/
@[global_simps, irreducible] def _root_.own_key_timelock.field.P : Std.U32 := 3329#u32

/-- [own_key_timelock::field::W]
    Source: 'own-key-timelock/src/field.rs' -/
@[global_simps, irreducible] def _root_.own_key_timelock.field.W : Std.Usize := 21#usize

/-- [own_key_timelock::field::VALUE_BYTES]
    Source: 'own-key-timelock/src/field.rs' -/
@[global_simps, irreducible] def _root_.own_key_timelock.field.VALUE_BYTES : Std.Usize := 32#usize

/-- [own_key_timelock::field::fold]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.fold (x : Std.U32) : Result Std.U16 := do
  let y ← lift (core.num.U32.wrapping_sub x field.P)
  let i ← y >>> 31#i32
  let i1 ← lift (core.num.U32.wrapping_sub 0#u32 i)
  let i2 ← lift (field.P &&& i1)
  let i3 ← lift (core.num.U32.wrapping_add y i2)
  ok (UScalar.cast .U16 i3)

/-- [own_key_timelock::field::add]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.add (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← lift (UScalar.cast .U32 b)
  let i2 ← i + i1
  field.fold i2

/-- [own_key_timelock::field::sub]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.sub (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← i + field.P
  let i2 ← lift (UScalar.cast .U32 b)
  let i3 ← i1 - i2
  field.fold i3

/-- [own_key_timelock::field::mul]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.mul (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U64 a)
  let i1 ← lift (UScalar.cast .U64 b)
  let x ← i * i1
  let i2 ← x * 5039#u64
  let i3 ← i2 >>> 24#i32
  let i4 ← lift (UScalar.cast .U64 field.P)
  let i5 ← i3 * i4
  let i6 ← x - i5
  let i7 ← lift (UScalar.cast .U32 i6)
  field.fold i7

/-- [own_key_timelock::field::inv]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.inv_loop.body
  (a : Std.U16) (iter : core.ops.range.Range Std.U32) (result : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done result)
  | some i =>
    let result1 ← field.mul result result
    let i1 ← field.P - 2#u32
    let i2 ← 11#u32 - i
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u32)
    if i4 = 1#u32
    then let result2 ← field.mul result1 a
         ok (cont (iter1, result2))
    else ok (cont (iter1, result1))

/-- [own_key_timelock::field::inv]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.inv_loop
  (iter : core.ops.range.Range Std.U32) (a : Std.U16) (result : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, result1) => field.inv_loop.body a iter1 result1)
    (iter, result)

/-- [own_key_timelock::field::inv]:
    Source: 'own-key-timelock/src/field.rs' -/
@[reducible]
def _root_.own_key_timelock.field.inv (a : Std.U16) : Result Std.U16 := do
  field.inv_loop { start := 0#u32, «end» := 12#u32 } a 1#u16

/-- [own_key_timelock::field::add_scaled]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.add_scaled_loop.body
  (a : Array Std.U16 21#usize) (c : Std.U16) (b : Array Std.U16 21#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U16 21#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    21#usize)) (Array Std.U16 21#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← field.mul c i2
    let i4 ← field.add i1 i3
    let a1 ← Array.update out i i4
    ok (cont (iter1, a1))

/-- [own_key_timelock::field::add_scaled]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 21#usize)
  (c : Std.U16) (b : Array Std.U16 21#usize) (out : Array Std.U16 21#usize) :
  Result (Array Std.U16 21#usize)
  := do
  loop
    (fun (iter1, out1) => field.add_scaled_loop.body a c b iter1 out1)
    (iter, out)

/-- [own_key_timelock::field::add_scaled]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.add_scaled
  (a : Array Std.U16 21#usize) (c : Std.U16) (b : Array Std.U16 21#usize) :
  Result (Array Std.U16 21#usize)
  := do
  let out := Array.repeat 21#usize 0#u16
  field.add_scaled_loop { start := 0#usize, «end» := field.W } a c b out

/-- [own_key_timelock::field::encode]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.encode_loop.body
  (v : Array Std.U16 21#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let a ← Array.index_usize v i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let b ← Array.index_usize v i3
    let i4 ← 3#usize * i
    let i5 ← lift (UScalar.cast .U8 a)
    let out1 ← Array.update out i4 i5
    let i6 ← a >>> 8#i32
    let i7 ← b <<< 4#i32
    let i8 ← lift (i6 ||| i7)
    let i9 ← 3#usize * i
    let i10 ← i9 + 1#usize
    let i11 ← lift (UScalar.cast .U8 i8)
    let out2 ← Array.update out1 i10 i11
    let i12 ← b >>> 4#i32
    let i13 ← 3#usize * i
    let i14 ← i13 + 2#usize
    let i15 ← lift (UScalar.cast .U8 i12)
    let a1 ← Array.update out2 i14 i15
    ok (cont (iter1, a1))

/-- [own_key_timelock::field::encode]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.encode_loop
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U16 21#usize)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => field.encode_loop.body v iter1 out1)
    (iter, out)

/-- [own_key_timelock::field::encode]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.encode
  (v : Array Std.U16 21#usize) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  let out1 ← field.encode_loop { start := 0#usize, «end» := 10#usize } v out
  let i ← Array.index_usize v 20#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← Array.update out1 30#usize i1
  let i2 ← Array.index_usize v 20#usize
  let i3 ← i2 >>> 8#i32
  let i4 ← lift (UScalar.cast .U8 i3)
  Array.update out2 31#usize i4

/-- [own_key_timelock::field::reduced]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.reduced_loop.body
  (v : Array Std.U16 21#usize) (iter : core.ops.range.Range Std.Usize)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i =>
    let i1 ← Array.index_usize v i
    let i2 ← lift (UScalar.cast .U32 i1)
    if i2 >= field.P
    then ok (cont (iter1, false))
    else ok (cont (iter1, fits))

/-- [own_key_timelock::field::reduced]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U16 21#usize)
  (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => field.reduced_loop.body v iter1 fits1)
    (iter, fits)

/-- [own_key_timelock::field::reduced]:
    Source: 'own-key-timelock/src/field.rs' -/
@[reducible]
def _root_.own_key_timelock.field.reduced (v : Array Std.U16 21#usize) : Result Bool := do
  field.reduced_loop { start := 0#usize, «end» := field.W } v true

/-- [own_key_timelock::field::decode]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.decode_loop.body
  (bytes : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Array Std.U16 21#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    21#usize)) (Array Std.U16 21#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Array.index_usize bytes i1
    let a ← lift (UScalar.cast .U16 i2)
    let i3 ← 3#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize bytes i4
    let b ← lift (UScalar.cast .U16 i5)
    let i6 ← 3#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Array.index_usize bytes i7
    let c ← lift (UScalar.cast .U16 i8)
    let i9 ← lift (b &&& 15#u16)
    let i10 ← i9 <<< 8#i32
    let i11 ← 2#usize * i
    let i12 ← lift (a ||| i10)
    let v1 ← Array.update v i11 i12
    let i13 ← b >>> 4#i32
    let i14 ← c <<< 4#i32
    let i15 ← 2#usize * i
    let i16 ← i15 + 1#usize
    let i17 ← lift (i13 ||| i14)
    let a1 ← Array.update v1 i16 i17
    ok (cont (iter1, a1))

/-- [own_key_timelock::field::decode]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.decode_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (v : Array Std.U16 21#usize) :
  Result (Array Std.U16 21#usize)
  := do
  loop
    (fun (iter1, v1) => field.decode_loop.body bytes iter1 v1)
    (iter, v)

/-- [own_key_timelock::field::decode]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.decode
  (bytes : Array Std.U8 32#usize) :
  Result (Option (Array Std.U16 21#usize))
  := do
  let v := Array.repeat 21#usize 0#u16
  let v1 ← field.decode_loop { start := 0#usize, «end» := 10#usize } bytes v
  let i ← Array.index_usize bytes 30#usize
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 ← Array.index_usize bytes 31#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← i3 <<< 8#i32
  let i5 ← lift (i1 ||| i4)
  let v2 ← Array.update v1 20#usize i5
  let b ← field.reduced v2
  if b
  then ok (some v2)
  else ok none

/-- [own_key_timelock::field::poly]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.poly_loop.body
  (a : Slice (Array Std.U16 21#usize)) (z : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U16 21#usize)
  (power : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    21#usize) × Std.U16) (Array Std.U16 21#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let power1 ← field.mul power z
    let a1 ← Slice.index_usize a i
    let sum1 ← field.add_scaled sum power1 a1
    ok (cont (iter1, sum1, power1))

/-- [own_key_timelock::field::poly]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.poly_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U16 21#usize))
  (z : Std.U16) (sum : Array Std.U16 21#usize) (power : Std.U16) :
  Result (Array Std.U16 21#usize)
  := do
  loop
    (fun (iter1, sum1, power1) => field.poly_loop.body a z iter1 sum1 power1)
    (iter, sum, power)

/-- [own_key_timelock::field::poly]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.poly
  (t : Std.Usize) (sigma : Array Std.U16 21#usize)
  (a : Slice (Array Std.U16 21#usize)) (z : Std.U16) :
  Result (Array Std.U16 21#usize)
  := do
  let i ← t - 1#usize
  field.poly_loop { start := 0#usize, «end» := i } a z sigma 1#u16

/-- [own_key_timelock::field::weight]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.weight_loop.body
  (x : Slice Std.U16) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (above : Std.U16) (below : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16 × Std.U16)
    (Std.U16 × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some i =>
    if i != j
    then
      let i1 ← Slice.index_usize x i
      let above1 ← field.mul above i1
      let i2 ← Slice.index_usize x i
      let i3 ← Slice.index_usize x j
      let i4 ← field.sub i2 i3
      let below1 ← field.mul below i4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [own_key_timelock::field::weight]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.weight_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U16) (j : Std.Usize)
  (above : Std.U16) (below : Std.U16) :
  Result (Std.U16 × Std.U16)
  := do
  loop
    (fun (iter1, above1, below1) => field.weight_loop.body x j iter1 above1
      below1)
    (iter, above, below)

/-- [own_key_timelock::field::weight]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.weight
  (t : Std.Usize) (x : Slice Std.U16) (j : Std.Usize) : Result Std.U16 := do
  let (above, below) ←
    field.weight_loop { start := 0#usize, «end» := t } x j 1#u16 1#u16
  let i ← field.inv below
  field.mul above i

/-- [own_key_timelock::field::at_zero]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_key_timelock.field.at_zero_loop.body
  (t : Std.Usize) (x : Slice Std.U16) (y : Slice (Array Std.U16 21#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U16 21#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    21#usize)) (Array Std.U16 21#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← field.weight t x j
    let a ← Slice.index_usize y j
    let sum1 ← field.add_scaled sum i a
    ok (cont (iter1, sum1))

/-- [own_key_timelock::field::at_zero]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_key_timelock.field.at_zero_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (x : Slice Std.U16)
  (y : Slice (Array Std.U16 21#usize)) (sum : Array Std.U16 21#usize) :
  Result (Array Std.U16 21#usize)
  := do
  loop
    (fun (iter1, sum1) => field.at_zero_loop.body t x y iter1 sum1)
    (iter, sum)

/-- [own_key_timelock::field::at_zero]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_key_timelock.field.at_zero
  (t : Std.Usize) (x : Slice Std.U16) (y : Slice (Array Std.U16 21#usize)) :
  Result (Array Std.U16 21#usize)
  := do
  let sum := Array.repeat 21#usize 0#u16
  field.at_zero_loop { start := 0#usize, «end» := t } t x y sum

end own_key_timelock
