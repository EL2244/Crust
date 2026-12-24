-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::small::times]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.times_loop.body
  (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 9#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize) × Std.U64) (Array Std.U64 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← lift (core.num.U64.wrapping_mul i m)
    let y ← lift (core.num.U64.wrapping_add i1 carry)
    let i2 ← lift (y &&& 4294967295#u64)
    let carry1 ← y >>> 32#i32
    let a ← Array.update x k i2
    ok (cont (iter1, a, carry1))

/-- [frazil::small::times]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.times_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 9#usize)
  (m : Std.U64) (carry : Std.U64) :
  Result (Array Std.U64 9#usize)
  := do
  loop
    (fun (iter1, x1, carry1) => small.times_loop.body m iter1 x1 carry1)
    (iter, x, carry)

/-- [frazil::small::times]:
    Source: 'frazil/src/small.rs' -/
@[reducible]
def _root_.frazil.small.times
  (x : Array Std.U64 9#usize) (m : Std.U64) (a : Std.U64) :
  Result (Array Std.U64 9#usize)
  := do
  small.times_loop { start := 0#usize, «end» := 9#usize } x m a

/-- [frazil::small::{frazil::small::Modulus}::count]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.count_loop.body
  (self : small.Modulus) (limbs : Array Std.U64 9#usize) (out : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 9#usize) × Std.Usize) Std.Usize)
  := do
  let i ← Array.index_usize limbs 8#usize
  if i = 0#u64
  then
    let limbs1 ← small.times limbs self.m 0#u64
    let out1 ← out + 1#usize
    ok (cont (limbs1, out1))
  else ok (done out)

/-- [frazil::small::{frazil::small::Modulus}::count]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.count_loop
  (self : small.Modulus) (limbs : Array Std.U64 9#usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (limbs1, out1) => small.Modulus.count_loop.body self limbs1 out1)
    (limbs, out)

/-- [frazil::small::{frazil::small::Modulus}::count]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.count (self : small.Modulus) : Result Std.Usize := do
  let limbs := Array.repeat 9#usize 0#u64
  let a ← Array.update limbs 0#usize 1#u64
  small.Modulus.count_loop self a 0#usize

/-- [frazil::small::{frazil::small::Modulus}::reduce]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.reduce
  (self : small.Modulus) (x : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← lift (UScalar.cast .U128 self.over)
  let i2 ← lift (core.num.U128.wrapping_mul i i1)
  let i3 ← i2 >>> 64#i32
  let guess ← lift (UScalar.cast .U64 i3)
  let i4 ← lift (core.num.U64.wrapping_mul guess self.m)
  let i5 ← lift (core.num.U64.wrapping_sub x i4)
  let y ← lift (core.num.U64.wrapping_sub i5 self.m)
  let i6 ← y >>> 63#i32
  let i7 ← core.num.U64.wrapping_neg i6
  let i8 ← lift (self.m &&& i7)
  ok (core.num.U64.wrapping_add y i8)

/-- [frazil::small::{frazil::small::Modulus}::mul]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.mul
  (self : small.Modulus) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_mul a b)
  small.Modulus.reduce self i

/-- [frazil::small::{frazil::small::Modulus}::sub]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.sub
  (self : small.Modulus) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a self.m)
  let i1 ← lift (core.num.U64.wrapping_sub i b)
  small.Modulus.reduce self i1

/-- [frazil::small::{frazil::small::Modulus}::inverse]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.inverse_loop.body
  (r : Std.U64) (i : Std.U64) (r1 : Std.U64) (next : Std.U64) (s : Std.U64)
  (t : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64 × Std.U64 × Std.U64) Std.U64)
  := do
  if next != 0#u64
  then
    let k ← r1 / next
    let next1 ← r1 % next
    let i1 ← small.Modulus.mul { m := r, «over» := i } k t
    let t1 ← small.Modulus.sub { m := r, «over» := i } s i1
    ok (cont (next, next1, t, t1))
  else ok (done s)

/-- [frazil::small::{frazil::small::Modulus}::inverse]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.inverse_loop
  (r : Std.U64) (i : Std.U64) (r1 : Std.U64) (next : Std.U64) (s : Std.U64)
  (t : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (r2, next1, s1, t1) => small.Modulus.inverse_loop.body r i r2 next1 s1
      t1)
    (r1, next, s, t)

/-- [frazil::small::{frazil::small::Modulus}::inverse]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.inverse
  (self : small.Modulus) (a : Std.U64) : Result Std.U64 := do
  let next ← a % self.m
  small.Modulus.inverse_loop self.m self.over self.m next 0#u64 1#u64

/-- [frazil::small::{frazil::small::Modulus}::new]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.new (m : Std.U64) : Result small.Modulus := do
  let i ← core.num.U64.MAX / m
  ok { m, «over» := i }

/-- [frazil::small::PACKED]
    Source: 'frazil/src/small.rs' -/
@[global_simps, irreducible] def _root_.frazil.small.PACKED : Std.Usize := 33#usize

/-- [frazil::small::{frazil::small::Modulus}::add]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.add
  (self : small.Modulus) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_add a b)
  small.Modulus.reduce self i

/-- [frazil::small::{frazil::small::Modulus}::pack]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.pack_loop0.body
  (self : small.Modulus) (values : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize)) (Array Std.U64 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let i1 := Slice.len values
    let i2 ← i1 - 1#usize
    let i3 ← i2 - i
    let i4 ← Slice.index_usize values i3
    let limbs1 ← small.times limbs self.m i4
    ok (cont (iter1, limbs1))

/-- [frazil::small::{frazil::small::Modulus}::pack]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (self : small.Modulus)
  (values : Slice Std.U64) (limbs : Array Std.U64 9#usize) :
  Result (Array Std.U64 9#usize)
  := do
  loop
    (fun (iter1, limbs1) => small.Modulus.pack_loop0.body self values iter1
      limbs1)
    (iter, limbs)

/-- [frazil::small::{frazil::small::Modulus}::pack]: loop body 1:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.pack_loop1.body
  (limbs : Array Std.U64 9#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 33#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    33#usize)) (Array Std.U8 33#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 4#usize
    let i2 ← Array.index_usize limbs i1
    let i3 ← i % 4#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let a ← Array.update out i i6
    ok (cont (iter1, a))

/-- [frazil::small::{frazil::small::Modulus}::pack]: loop 1:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.pack_loop1
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 9#usize)
  (out : Array Std.U8 33#usize) :
  Result (Array Std.U8 33#usize)
  := do
  loop
    (fun (iter1, out1) => small.Modulus.pack_loop1.body limbs iter1 out1)
    (iter, out)

/-- [frazil::small::{frazil::small::Modulus}::pack]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.pack
  (self : small.Modulus) (values : Slice Std.U64) :
  Result (Array Std.U8 33#usize)
  := do
  let limbs := Array.repeat 9#usize 0#u64
  let out := Array.repeat 33#usize 0#u8
  let i := Slice.len values
  let limbs1 ←
    small.Modulus.pack_loop0 { start := 0#usize, «end» := i } self values limbs
  let out1 ←
    small.Modulus.pack_loop1 { start := 0#usize, «end» := small.PACKED } limbs1
      out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) limbs1
  ok out1

/-- [frazil::small::{frazil::small::Modulus}::draw]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.draw_loop.body
  (i : Std.U64) (i1 : Std.U64) (size : Std.Usize) (room : Std.U64)
  (s : mldsa.keccak.Stream) (out : Slice Std.U64)
  (bytes : Array Std.U8 4#usize) («at» : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Slice Std.U64) × (Array Std.U8
    4#usize) × Std.Usize) (mldsa.keccak.Stream × (Slice Std.U64) × (Array
    Std.U8 4#usize)))
  := do
  let i2 := Slice.len out
  if «at» < i2
  then
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := size }
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let bytes1 := index_mut_back s3
    let i3 ← lift (core.num.U32.from_le_bytes bytes1)
    let x ← lift (UScalar.cast .U64 i3)
    let i4 ← small.Modulus.reduce { m := i, «over» := i1 } x
    let s4 ← Slice.update out «at» i4
    let i5 ← lift (core.num.U64.wrapping_sub x room)
    let i6 ← i5 >>> 63#i32
    let i7 ← ct.open core.marker.CopyU64 i6
    let i8 ← lift (UScalar.cast .Usize i7)
    let at1 ← «at» + i8
    ok (cont (s2, s4, bytes1, at1))
  else ok (done (s, out, bytes))

/-- [frazil::small::{frazil::small::Modulus}::draw]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.draw_loop
  (i : Std.U64) (i1 : Std.U64) (s : mldsa.keccak.Stream) (out : Slice Std.U64)
  (size : Std.Usize) (room : Std.U64) (bytes : Array Std.U8 4#usize)
  («at» : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U64) × (Array Std.U8 4#usize))
  := do
  loop
    (fun (s1, out1, bytes1, at1) => small.Modulus.draw_loop.body i i1 size room
      s1 out1 bytes1 at1)
    (s, out, bytes, «at»)

/-- [frazil::small::{frazil::small::Modulus}::draw]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.draw
  (self : small.Modulus) (s : mldsa.keccak.Stream) (out : Slice Std.U64) :
  Result (mldsa.keccak.Stream × (Slice Std.U64))
  := do
  let size ← if self.m < 256#u64
             then ok 2#usize
             else ok 4#usize
  let i ← 8#usize * size
  let i1 ← 1#u64 <<< i
  let i2 ← i1 / self.m
  let room ← i2 * self.m
  let bytes := Array.repeat 4#usize 0#u8
  let (s1, out1, bytes1) ←
    small.Modulus.draw_loop self.m self.over s out size room bytes 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s1, out1)

/-- [frazil::small::{frazil::small::Modulus}::phi]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.phi_loop.body
  (self : small.Modulus) (set : Std.U32) (j : Std.Usize)
  (iter : core.ops.range.Range Std.U64) («over» : Std.U64) (under : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done («over», under))
  | some u =>
    let i ← set >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← u + 1#u64
      let i3 ← lift (UScalar.cast .U64 j)
      let i4 ← i3 + 1#u64
      let i5 ← small.Modulus.sub self i2 i4
      let over1 ← small.Modulus.mul self «over» i5
      let i6 ← u + 1#u64
      let under1 ← small.Modulus.mul self under i6
      ok (cont (iter1, over1, under1))
    else ok (cont (iter1, «over», under))

/-- [frazil::small::{frazil::small::Modulus}::phi]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.phi_loop
  (iter : core.ops.range.Range Std.U64) (self : small.Modulus) (set : Std.U32)
  (j : Std.Usize) («over» : Std.U64) (under : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, under1) => small.Modulus.phi_loop.body self set j iter1
      over1 under1)
    (iter, «over», under)

/-- [frazil::small::{frazil::small::Modulus}::phi]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.phi
  (self : small.Modulus) (set : Std.U32) (j : Std.Usize) : Result Std.U64 := do
  let («over», under) ←
    small.Modulus.phi_loop { start := 0#u64, «end» := 32#u64 } self set j 1#u64
      1#u64
  let i ← small.Modulus.inverse self under
  small.Modulus.mul self «over» i

/-- [frazil::small::{frazil::small::Modulus}::lagrange]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.lagrange
  (self : small.Modulus) (panel : Std.U32) (j : Std.Usize) :
  Result Std.U64
  := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← small.Modulus.phi self i2 j
  small.Modulus.inverse self i3

/-- [frazil::small::divide]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.divide_loop.body
  (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 9#usize) (rest : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize) × Std.U64) (Std.U64 × (Array Std.U64 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rest, x))
  | some k =>
    let i ← rest <<< 32#i32
    let i1 ← 8#usize - k
    let i2 ← Array.index_usize x i1
    let y ← lift (i ||| i2)
    let i3 ← y / m
    let rest1 ← y % m
    let i4 ← 8#usize - k
    let a ← Array.update x i4 i3
    ok (cont (iter1, a, rest1))

/-- [frazil::small::divide]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.divide_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 9#usize)
  (m : Std.U64) (rest : Std.U64) :
  Result (Std.U64 × (Array Std.U64 9#usize))
  := do
  loop
    (fun (iter1, x1, rest1) => small.divide_loop.body m iter1 x1 rest1)
    (iter, x, rest)

/-- [frazil::small::divide]:
    Source: 'frazil/src/small.rs' -/
@[reducible]
def _root_.frazil.small.divide
  (x : Array Std.U64 9#usize) (m : Std.U64) :
  Result (Std.U64 × (Array Std.U64 9#usize))
  := do
  small.divide_loop { start := 0#usize, «end» := 9#usize } x m 0#u64

/-- [frazil::small::{frazil::small::Modulus}::unpack]: loop body 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.unpack_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (limbs : Array Std.U64 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize)) (Array Std.U64 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 4#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 4#usize
    let i7 ← Array.index_usize limbs i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update limbs i6 i8
    ok (cont (iter1, a))

/-- [frazil::small::{frazil::small::Modulus}::unpack]: loop 0:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.unpack_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (limbs : Array Std.U64 9#usize) :
  Result (Array Std.U64 9#usize)
  := do
  loop
    (fun (iter1, limbs1) => small.Modulus.unpack_loop0.body b iter1 limbs1)
    (iter, limbs)

/-- [frazil::small::{frazil::small::Modulus}::unpack]: loop body 1:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.unpack_loop1.body
  (self : small.Modulus) (iter : core.ops.range.Range Std.Usize)
  (limbs : Array Std.U64 9#usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    9#usize) × (alloc.vec.Vec Std.U64)) ((Array Std.U64 9#usize) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (limbs, out))
  | some _ =>
    let (i, limbs1) ← small.divide limbs self.m
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, limbs1, out1))

/-- [frazil::small::{frazil::small::Modulus}::unpack]: loop 1:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.unpack_loop1
  (iter : core.ops.range.Range Std.Usize) (self : small.Modulus)
  (limbs : Array Std.U64 9#usize) (out : alloc.vec.Vec Std.U64) :
  Result ((Array Std.U64 9#usize) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, limbs1, out1) => small.Modulus.unpack_loop1.body self iter1
      limbs1 out1)
    (iter, limbs, out)

/-- [frazil::small::{frazil::small::Modulus}::unpack]: loop body 2:
    Source: 'frazil/src/small.rs' -/
@[rust_loop_body]
def _root_.frazil.small.Modulus.unpack_loop2.body
  (limbs : Array Std.U64 9#usize) (iter : core.ops.range.Range Std.Usize)
  (left : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some k =>
    let i ← Array.index_usize limbs k
    let left1 ← lift (left ||| i)
    ok (cont (iter1, left1))

/-- [frazil::small::{frazil::small::Modulus}::unpack]: loop 2:
    Source: 'frazil/src/small.rs' -/
@[rust_loop]
def _root_.frazil.small.Modulus.unpack_loop2
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 9#usize)
  (left : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, left1) => small.Modulus.unpack_loop2.body limbs iter1 left1)
    (iter, left)

/-- [frazil::small::{frazil::small::Modulus}::unpack]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.unpack
  (self : small.Modulus) (b : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U64))
  := do
  let limbs := Array.repeat 9#usize 0#u64
  let out := alloc.vec.Vec.with_capacity Std.U64 count
  let limbs1 ←
    small.Modulus.unpack_loop0 { start := 0#usize, «end» := small.PACKED } b
      limbs
  let (limbs2, out1) ←
    small.Modulus.unpack_loop1 { start := 0#usize, «end» := count } self limbs1
      out
  let left ←
    small.Modulus.unpack_loop2 { start := 0#usize, «end» := 9#usize } limbs2
      0#u64
  if left = 0#u64
  then ok (some out1)
  else ok none

/-- [frazil::small::{impl core::clone::Clone for frazil::small::Modulus}::clone]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.Insts.CoreCloneClone.clone
  (self : small.Modulus) : Result small.Modulus := do
  ok self

/-- Trait implementation: [frazil::small::{impl core::clone::Clone for frazil::small::Modulus}]
    Source: 'frazil/src/small.rs' -/
@[reducible]
def _root_.frazil.small.Modulus.Insts.CoreCloneClone : core.clone.Clone small.Modulus := {
  clone := small.Modulus.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::small::{impl core::marker::Copy for frazil::small::Modulus}]
    Source: 'frazil/src/small.rs' -/
@[reducible]
def _root_.frazil.small.Modulus.Insts.CoreMarkerCopy : core.marker.Copy small.Modulus := {
  cloneInst := small.Modulus.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::small::{impl core::marker::StructuralPartialEq for frazil::small::Modulus}]
    Source: 'frazil/src/small.rs' -/
@[reducible]
def _root_.frazil.small.Modulus.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq small.Modulus := {
}

/-- [frazil::small::{impl core::cmp::PartialEq<frazil::small::Modulus> for frazil::small::Modulus}::eq]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.Insts.CoreCmpPartialEqModulus.eq
  (self : small.Modulus) (other : small.Modulus) : Result Bool := do
  if self.m = other.m
  then ok (self.over = other.over)
  else ok false

/-- Trait implementation: [frazil::small::{impl core::cmp::PartialEq<frazil::small::Modulus> for frazil::small::Modulus}]
    Source: 'frazil/src/small.rs' -/
@[reducible]
impl_def small.Modulus.Insts.CoreCmpPartialEqModulus : core.cmp.PartialEq
  small.Modulus small.Modulus := {
  eq := small.Modulus.Insts.CoreCmpPartialEqModulus.eq
  ne := core.cmp.PartialEq.ne.trait_default
    small.Modulus.Insts.CoreCmpPartialEqModulus
}

/-- [frazil::small::{impl core::cmp::Eq for frazil::small::Modulus}::assert_fields_are_eq]:
    Source: 'frazil/src/small.rs' -/
def _root_.frazil.small.Modulus.Insts.CoreCmpEq.assert_fields_are_eq
  (self : small.Modulus) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::small::{impl core::cmp::Eq for frazil::small::Modulus}]
    Source: 'frazil/src/small.rs' -/
@[reducible]
def _root_.frazil.small.Modulus.Insts.CoreCmpEq : core.cmp.Eq small.Modulus := {
  partialEqInst := small.Modulus.Insts.CoreCmpPartialEqModulus
  assert_fields_are_eq := small.Modulus.Insts.CoreCmpEq.assert_fields_are_eq
}

end frazil
