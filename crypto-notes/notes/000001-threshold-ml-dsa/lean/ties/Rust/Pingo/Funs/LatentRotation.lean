-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Params
import Rust.Std.Extra.Euclid
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::latent::rotation::ENTRY_BITS]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[global_simps, irreducible] def _root_.pingo.latent.rotation.ENTRY_BITS : Std.U32 := 28#u32

/-- [pingo::latent::rotation::VOID]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.rotation.VOID : Result Std.U128 := do
  let i ← 2#u32 * latent.rotation.ENTRY_BITS
  37600#u128 <<< i

/-- [pingo::latent::rotation::CHUNK]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[global_simps, irreducible] def _root_.pingo.latent.rotation.CHUNK : Std.Usize := 136#usize

/-- [pingo::latent::rotation::pair::ONE]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.rotation.pair.ONE : Result Std.I128 := 1#i128 <<< 48#i32

/-- [pingo::latent::rotation::pair::mul]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.pair.mul
  (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← a * b
  let i1 ← latent.rotation.pair.ONE
  let i2 ← i1 / 2#i128
  let i3 ← i + i2
  i3 >>> 48#i32

/-- [pingo::latent::rotation::pair]: loop body 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.pair_loop0.body
  (t : Std.I128) (iter : core.ops.range.Range Std.I128) (term : Std.I128)
  (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128 × Std.I128)
    Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← 2#i128 * k
    let i1 ← i + 1#i128
    let i2 ← term / i1
    let sum1 ← sum + i2
    let i3 ← latent.rotation.pair.mul t t
    let term1 ← latent.rotation.pair.mul term i3
    ok (cont (iter1, term1, sum1))

/-- [pingo::latent::rotation::pair]: loop 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.pair_loop0
  (iter : core.ops.range.Range Std.I128) (t : Std.I128) (term : Std.I128)
  (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, term1, sum1) => latent.rotation.pair_loop0.body t iter1 term1
      sum1)
    (iter, term, sum)

/-- [pingo::latent::rotation::pair]: loop body 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.pair_loop1.body
  (a : Std.I128) (iter : core.ops.range.Range Std.I128) (c : Std.I128)
  (s : Std.I128) (tc : Std.I128) (ts : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128 × Std.I128 ×
    Std.I128 × Std.I128) (Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done (c, s))
  | some k =>
    let i ← latent.rotation.pair.mul a a
    let i1 ← latent.rotation.pair.mul tc i
    let i2 ← -. i1
    let i3 ← 2#i128 * k
    let i4 ← i3 - 1#i128
    let i5 ← 2#i128 * k
    let i6 ← i4 * i5
    let tc1 ← i2 / i6
    let i7 ← latent.rotation.pair.mul a a
    let i8 ← latent.rotation.pair.mul ts i7
    let i9 ← -. i8
    let i10 ← 2#i128 * k
    let i11 ← 2#i128 * k
    let i12 ← i11 + 1#i128
    let i13 ← i10 * i12
    let ts1 ← i9 / i13
    let c1 ← c + tc1
    let s1 ← s + ts1
    ok (cont (iter1, c1, s1, tc1, ts1))

/-- [pingo::latent::rotation::pair]: loop 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.pair_loop1
  (iter : core.ops.range.Range Std.I128) (a : Std.I128) (c : Std.I128)
  (s : Std.I128) (tc : Std.I128) (ts : Std.I128) :
  Result (Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, c1, s1, tc1, ts1) => latent.rotation.pair_loop1.body a iter1
      c1 s1 tc1 ts1)
    (iter, c, s, tc, ts)

/-- [pingo::latent::rotation::pair]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.pair
  (x : Std.U64) (y : Std.U64) : Result (Std.I128 × Std.I128) := do
  let i ← lift (UScalar.hcast .I128 x)
  let x1 ← i + 1#i128
  let i1 ← lift (core.num.I128.leading_zeros x1)
  let i2 ← lift (UScalar.hcast .I128 i1)
  let lead ← 127#i128 - i2
  let i3 ← x1 <<< 48#i32
  let m ← i3 >>> lead
  let i4 ← latent.rotation.pair.ONE
  let i5 ← m - i4
  let i6 ← i5 <<< 48#i32
  let i7 ← latent.rotation.pair.ONE
  let i8 ← m + i7
  let t ← i6 / i8
  let sum ←
    latent.rotation.pair_loop0 { start := 0#i128, «end» := 16#i128 } t t 0#i128
  let i9 ← 2#i128 * sum
  let i10 ← lead - 64#i128
  let i11 ← i10 * 195103586505167#i128
  let i12 ← i9 + i11
  let i13 ← (-2)#i128 * i12
  let i14 ← lift (IScalar.hcast .U128 i13)
  let i15 ← i14 <<< 48#i32
  let i16 ← core.num.U128.isqrt i15
  let r ← lift (UScalar.hcast .I128 i16)
  let i17 ← y >>> 16#i32
  let v ← lift (UScalar.hcast .I128 i17)
  let i18 ← latent.rotation.pair.ONE
  let i19 ← i18 / 8#i128
  let o ← v / i19
  let i20 ← latent.rotation.pair.ONE
  let i21 ← i20 / 8#i128
  let w ← v % i21
  let i22 ← o % 2#i128
  let w1 ←
    if i22 = 1#i128
    then do
         let i23 ← latent.rotation.pair.ONE
         let i24 ← i23 / 8#i128
         i24 - w
    else ok w
  let a ← latent.rotation.pair.mul w1 1768559438007110#i128
  let c ← latent.rotation.pair.ONE
  let tc ← latent.rotation.pair.ONE
  let (c1, s) ←
    latent.rotation.pair_loop1 { start := 1#i128, «end» := 9#i128 } a c a tc a
  let i23 ← o % 2#i128
  let (c2, s1) ← if i23 = 1#i128
                 then ok (s, c1)
                 else ok (c1, s)
  let i24 ← -. s1
  let i25 ← -. c2
  let i26 ← -. s1
  let i27 ← -. c2
  let i28 ← lift (IScalar.hcast .Usize o)
  let i29 ← i28 / 2#usize
  let (c3, _) ←
    Array.index_usize
      (Array.make 4#usize [ (c2, s1), (i24, c2), (i25, i26), (s1, i27) ]) i29
  let (_, s2) ←
    Array.index_usize
      (Array.make 4#usize [ (c2, s1), (i24, c2), (i25, i26), (s1, i27) ]) i29
  let i30 ← latent.rotation.pair.mul r c3
  let i31 ← latent.rotation.pair.mul r s2
  ok (i30, i31)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::new]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Pairs.new
  {S : Type} (SourceInst : latent.rotation.Source S) (source : S) :
  Result (latent.rotation.Pairs S)
  := do
  let a := Array.repeat 136#usize 0#u64
  let a1 := Array.repeat 136#usize 0#i64
  ok { source, words := a, values := a1, «at» := latent.rotation.CHUNK }

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::refill::DOWN]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.rotation.Pairs.refill.DOWN : Result Std.U32 :=
  48#u32 - latent.rotation.ENTRY_BITS

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::refill]: loop body 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Pairs.refill_loop0.body
  (a : Array Std.U64 136#usize) (iter : core.ops.range.Range Std.Usize)
  (a1 : Array Std.I64 136#usize) («open» : Array Bool 68#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    136#usize) × (Array Bool 68#usize)) ((Array Std.I64 136#usize) × (Array
    Bool 68#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a1, «open»))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize a i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize a i4
    let (a2, b, close) ← latent.rotation.propose i2 i5
    let i6 ← 2#usize * i
    let a3 ← Array.update a1 i6 a2
    let i7 ← 2#usize * i
    let i8 ← i7 + 1#usize
    let a4 ← Array.update a3 i8 b
    let a5 ← Array.update «open» i close
    ok (cont (iter1, a4, a5))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::refill]: loop 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Pairs.refill_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 136#usize)
  (a1 : Array Std.I64 136#usize) («open» : Array Bool 68#usize) :
  Result ((Array Std.I64 136#usize) × (Array Bool 68#usize))
  := do
  loop
    (fun (iter1, a2, open1) => latent.rotation.Pairs.refill_loop0.body a iter1
      a2 open1)
    (iter, a1, «open»)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::refill]: loop body 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Pairs.refill_loop1.body
  (a : Array Std.U64 136#usize) («open» : Array Bool 68#usize)
  (iter : core.ops.range.Range Std.Usize) (a1 : Array Std.I64 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    136#usize)) (Array Std.I64 136#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a1)
  | some i =>
    let b ← Array.index_usize «open» i
    if b
    then
      let i1 ← 2#usize * i
      let i2 ← Array.index_usize a i1
      let i3 ← 2#usize * i
      let i4 ← i3 + 1#usize
      let i5 ← Array.index_usize a i4
      let (a2, b1) ← latent.rotation.pair i2 i5
      let i6 ← latent.rotation.Pairs.refill.DOWN
      let i7 ← i6 - 1#u32
      let i8 ← 1#i128 <<< i7
      let i9 ← a2 + i8
      let i10 ← latent.rotation.Pairs.refill.DOWN
      let i11 ← i9 >>> i10
      let i12 ← 2#usize * i
      let i13 ← lift (IScalar.cast .I64 i11)
      let a3 ← Array.update a1 i12 i13
      let i14 ← latent.rotation.Pairs.refill.DOWN
      let i15 ← i14 - 1#u32
      let i16 ← 1#i128 <<< i15
      let i17 ← b1 + i16
      let i18 ← latent.rotation.Pairs.refill.DOWN
      let i19 ← i17 >>> i18
      let i20 ← 2#usize * i
      let i21 ← i20 + 1#usize
      let i22 ← lift (IScalar.cast .I64 i19)
      let a4 ← Array.update a3 i21 i22
      ok (cont (iter1, a4))
    else ok (cont (iter1, a1))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::refill]: loop 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Pairs.refill_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 136#usize)
  (a1 : Array Std.I64 136#usize) («open» : Array Bool 68#usize) :
  Result (Array Std.I64 136#usize)
  := do
  loop
    (fun (iter1, a2) => latent.rotation.Pairs.refill_loop1.body a «open» iter1
      a2)
    (iter, a1)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::refill]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Pairs.refill
  {S : Type} (SourceInst : latent.rotation.Source S)
  (self : latent.rotation.Pairs S) :
  Result (latent.rotation.Pairs S)
  := do
  let (t, a) ← SourceInst.fill self.source self.words
  let «open» := Array.repeat 68#usize false
  let i ← latent.rotation.CHUNK / 2#usize
  let (a1, open1) ←
    latent.rotation.Pairs.refill_loop0 { start := 0#usize, «end» := i } a
      self.values «open»
  let i1 ← latent.rotation.CHUNK / 2#usize
  let a2 ←
    latent.rotation.Pairs.refill_loop1 { start := 0#usize, «end» := i1 } a a1
      open1
  ok { source := t, words := a, values := a2, «at» := 0#usize }

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::word]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Pairs.word
  {S : Type} (SourceInst : latent.rotation.Source S)
  (self : latent.rotation.Pairs S) :
  Result (Std.U64 × (latent.rotation.Pairs S))
  := do
  let self1 ←
    if self.at = latent.rotation.CHUNK
    then latent.rotation.Pairs.refill SourceInst self
    else ok self
  let i ← self1.at + 2#usize
  let i1 ← i - 2#usize
  let i2 ← Array.index_usize self1.words i1
  ok (i2, { self1 with «at» := i })

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::pair]: loop body 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Pairs.pair_loop.body
  {S : Type} (SourceInst : latent.rotation.Source S)
  (self : latent.rotation.Pairs S) :
  Result (ControlFlow (latent.rotation.Pairs S) (latent.rotation.Pairs S))
  := do
  let (i, self1) ← latent.rotation.Pairs.word SourceInst self
  let i1 ← 1#u64 <<< 28#i32
  if i < i1
  then ok (cont self1)
  else ok (done self1)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::pair]: loop 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Pairs.pair_loop
  {S : Type} (SourceInst : latent.rotation.Source S)
  (self : latent.rotation.Pairs S) :
  Result (latent.rotation.Pairs S)
  := do
  loop
    (fun self1 => latent.rotation.Pairs.pair_loop.body SourceInst self1)
    self

/-- [pingo::latent::rotation::{pingo::latent::rotation::Pairs<S>}::pair]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Pairs.pair
  {S : Type} (SourceInst : latent.rotation.Source S)
  (self : latent.rotation.Pairs S) :
  Result ((Std.I64 × Std.I64) × (latent.rotation.Pairs S))
  := do
  let self1 ← latent.rotation.Pairs.pair_loop SourceInst self
  let i ← self1.at - 2#usize
  let i1 ← Array.index_usize self1.values i
  let i2 ← self1.at - 1#usize
  let i3 ← Array.index_usize self1.values i2
  ok ((i1, i3), self1)

/-- [pingo::latent::rotation::start]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.start (t : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize * params.DIM
  let i1 ← i + 1#usize
  let i2 ← i1 - t
  let i3 ← t * i2
  i3 / 2#usize

/-- [pingo::latent::rotation::vector]: loop body 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.vector_loop0.body
  {S : Type} (SourceInst : latent.rotation.Source S) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pairs : latent.rotation.Pairs S)
  (vectors : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (latent.rotation.Pairs S) × (Slice Std.I64)) ((latent.rotation.Pairs S) ×
    (Slice Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, vectors))
  | some i =>
    let ((a, b), pairs1) ← latent.rotation.Pairs.pair SourceInst pairs
    let i1 ← 2#usize * i
    let i2 ← «at» + i1
    let vectors1 ← Slice.update vectors i2 a
    let i3 ← 2#usize * i
    let i4 ← «at» + i3
    let i5 ← i4 + 1#usize
    let s ← Slice.update vectors1 i5 b
    ok (cont (iter1, pairs1, s))

/-- [pingo::latent::rotation::vector]: loop 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.vector_loop0
  {S : Type} (SourceInst : latent.rotation.Source S)
  (iter : core.ops.range.Range Std.Usize) (pairs : latent.rotation.Pairs S)
  (vectors : Slice Std.I64) («at» : Std.Usize) :
  Result ((latent.rotation.Pairs S) × (Slice Std.I64))
  := do
  loop
    (fun (iter1, pairs1, vectors1) => latent.rotation.vector_loop0.body
      SourceInst «at» iter1 pairs1 vectors1)
    (iter, pairs, vectors)

/-- [pingo::latent::rotation::vector]: loop body 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.vector_loop1.body
  (vectors : Slice Std.I64) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (n2 : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n2)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize vectors i1
    let i3 ← «at» + i
    let i4 ← Slice.index_usize vectors i3
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let i6 ← lift (IScalar.hcast .U128 i5)
    let n21 ← lift (core.num.U128.wrapping_add n2 i6)
    ok (cont (iter1, n21))

/-- [pingo::latent::rotation::vector]: loop 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.vector_loop1
  (iter : core.ops.range.Range Std.Usize) (vectors : Slice Std.I64)
  («at» : Std.Usize) (n2 : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, n21) => latent.rotation.vector_loop1.body vectors «at» iter1
      n21)
    (iter, n2)

/-- [pingo::latent::rotation::vector]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.vector
  {S : Type} (SourceInst : latent.rotation.Source S)
  (pairs : latent.rotation.Pairs S) (vectors : Slice Std.I64)
  («at» : Std.Usize) (m : Std.Usize) :
  Result (Std.U128 × (latent.rotation.Pairs S) × (Slice Std.I64))
  := do
  let i ← core.num.Usize.div_ceil m 2#usize
  let (pairs1, vectors1) ←
    latent.rotation.vector_loop0 SourceInst { start := 0#usize, «end» := i }
      pairs vectors «at»
  let n2 ←
    latent.rotation.vector_loop1 { start := 0#usize, «end» := m } vectors1 «at»
      0#u128
  ok (n2, pairs1, vectors1)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::read]: loop body 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Rotation.read_loop0_loop0.body
  {S : Type} (SourceInst : latent.rotation.Source S) («at» : Std.Usize)
  (m : Std.Usize) (pairs : latent.rotation.Pairs S)
  (vectors : alloc.vec.Vec Std.I64) (n2 : Std.U128) :
  Result (ControlFlow ((latent.rotation.Pairs S) × (alloc.vec.Vec Std.I64) ×
    Std.U128) ((latent.rotation.Pairs S) × (alloc.vec.Vec Std.I64) × Std.U128))
  := do
  let i ← 4#u128 * n2
  let i1 ← lift (UScalar.cast .U128 m)
  let i2 ← 2#u32 * latent.rotation.ENTRY_BITS
  let i3 ← i1 <<< i2
  if i < i3
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut vectors)
    let (n21, pairs1, s1) ← latent.rotation.vector SourceInst pairs s «at» m
    let vectors1 := deref_mut_back s1
    ok (cont (pairs1, vectors1, n21))
  else ok (done (pairs, vectors, n2))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::read]: loop 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Rotation.read_loop0_loop0
  {S : Type} (SourceInst : latent.rotation.Source S)
  (pairs : latent.rotation.Pairs S) (vectors : alloc.vec.Vec Std.I64)
  («at» : Std.Usize) (m : Std.Usize) (n2 : Std.U128) :
  Result ((latent.rotation.Pairs S) × (alloc.vec.Vec Std.I64) × Std.U128)
  := do
  loop
    (fun (pairs1, vectors1, n21) =>
      latent.rotation.Rotation.read_loop0_loop0.body SourceInst «at» m pairs1
      vectors1 n21)
    (pairs, vectors, n2)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::read]: loop body 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Rotation.read_loop0.body
  {S : Type} (SourceInst : latent.rotation.Source S)
  (iter : core.ops.range.Range Std.Usize) (pairs : latent.rotation.Pairs S)
  (vectors : alloc.vec.Vec Std.I64) (squares1 : alloc.vec.Vec Std.I128)
  (norms : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (latent.rotation.Pairs S) × (alloc.vec.Vec Std.I64) × (alloc.vec.Vec
    Std.I128) × Std.U128) ((latent.rotation.Pairs S) × (alloc.vec.Vec Std.I64)
    × (alloc.vec.Vec Std.I128) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, vectors, squares1, norms))
  | some t =>
    let «at» ← latent.rotation.start t
    let m ← params.DIM - t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut vectors)
    let (n2, pairs1, s1) ← latent.rotation.vector SourceInst pairs s «at» m
    let vectors1 := deref_mut_back s1
    let (pairs2, vectors2, n21) ←
      latent.rotation.Rotation.read_loop0_loop0 SourceInst pairs1 vectors1 «at»
        m n2
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        vectors2 «at»
    let i ← 4#u128 * n21
    let i1 ← core.num.U128.isqrt i
    let i2 ← core.num.U128.div_ceil i1 2#u128
    let r ← lift (UScalar.hcast .I64 i2)
    let i3 ← if x >= 0#i64
             then x + r
             else x - r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        vectors2 «at»
    let i4 ← lift (UScalar.hcast .I128 n21)
    let i5 ← lift (IScalar.cast .I128 r)
    let i6 ← lift (IScalar.cast .I128 r)
    let i7 ← core.num.I64.abs x
    let i8 ← lift (IScalar.cast .I128 i7)
    let i9 ← 2#i128 * i8
    let i10 ← i6 + i9
    let i11 ← i5 * i10
    let i12 ← i4 + i11
    let squares2 ← alloc.vec.Vec.push squares1 i12
    let norms1 ← norms + n21
    let vectors3 := index_mut_back i3
    ok (cont (iter1, pairs2, vectors3, squares2, norms1))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::read]: loop 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Rotation.read_loop0
  {S : Type} (SourceInst : latent.rotation.Source S)
  (iter : core.ops.range.Range Std.Usize) (pairs : latent.rotation.Pairs S)
  (vectors : alloc.vec.Vec Std.I64) (squares1 : alloc.vec.Vec Std.I128)
  (norms : Std.U128) :
  Result ((latent.rotation.Pairs S) × (alloc.vec.Vec Std.I64) × (alloc.vec.Vec
    Std.I128) × Std.U128)
  := do
  loop
    (fun (iter1, pairs1, vectors1, squares2, norms1) =>
      latent.rotation.Rotation.read_loop0.body SourceInst iter1 pairs1 vectors1
      squares2 norms1)
    (iter, pairs, vectors, squares1, norms)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::read]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Rotation.read
  {S : Type} (SourceInst : latent.rotation.Source S)
  (pairs : latent.rotation.Pairs S) :
  Result (latent.rotation.Rotation × (latent.rotation.Pairs S))
  := do
  let i ← latent.rotation.start params.DIM
  let i1 ← i + 1#usize
  let vectors ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let squares1 := alloc.vec.Vec.with_capacity Std.I128 params.DIM
  let (pairs1, vectors1, squares2, norms) ←
    latent.rotation.Rotation.read_loop0 SourceInst
      { start := 0#usize, «end» := params.DIM } pairs vectors squares1 0#u128
  ok ({ vectors := vectors1, squares := squares2, norms }, pairs1)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::reflection]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Rotation.reflection
  (self : latent.rotation.Rotation) (t : Std.Usize) :
  Result (Slice Std.I64)
  := do
  let i ← latent.rotation.start t
  let i1 ← t + 1#usize
  let i2 ← latent.rotation.start i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
    self.vectors { start := i, «end» := i2 }

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::void]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Rotation.void
  (self : latent.rotation.Rotation) : Result Bool := do
  let i ← latent.rotation.VOID
  ok (self.norms >= i)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop body 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Rotation.apply_loop0.body
  (self : latent.rotation.Rotation) (y : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (latent.rotation.Rotation × (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, z))
  | some i =>
    let i1 ← latent.rotation.start i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        self.vectors i1
    if i2 >= 0#i64
    then
      let i3 ← Slice.index_usize y i
      let i4 ← -. i3
      let z1 ← alloc.vec.Vec.push z i4
      ok (cont (iter1, z1))
    else
      let i3 ← Slice.index_usize y i
      let z1 ← alloc.vec.Vec.push z i3
      ok (cont (iter1, z1))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop 0:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Rotation.apply_loop0
  (iter : core.ops.range.Range Std.Usize) (self : latent.rotation.Rotation)
  (y : Slice Std.I128) (z : alloc.vec.Vec Std.I128) :
  Result (latent.rotation.Rotation × (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, z1) => latent.rotation.Rotation.apply_loop0.body self y iter1
      z1)
    (iter, z)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop body 2:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Rotation.apply_loop1_loop0.body
  (z : alloc.vec.Vec Std.I128) (t : Std.Usize) (v : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (dot : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dot)
  | some i =>
    let i1 ← Slice.index_usize v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← t + i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) z i3
    let i5 ← lift (core.num.I128.wrapping_mul i2 i4)
    let dot1 ← lift (core.num.I128.wrapping_add dot i5)
    ok (cont (iter1, dot1))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop 2:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Rotation.apply_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128)
  (t : Std.Usize) (v : Slice Std.I64) (dot : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, dot1) => latent.rotation.Rotation.apply_loop1_loop0.body z t v
      iter1 dot1)
    (iter, dot)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop body 3:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Rotation.apply_loop1_loop1.body
  (t : Std.Usize) (v : Slice Std.I64) (alpha : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← t + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) z i1
    let i3 ← Slice.index_usize v i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← lift (core.num.I128.wrapping_mul alpha i4)
    let i6 ← 1#i128 <<< 39#i32
    let i7 ← lift (core.num.I128.wrapping_add i5 i6)
    let i8 ← i7 >>> 40#i32
    let i9 ← lift (core.num.I128.wrapping_sub i2 i8)
    let i10 ← t + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        z i10
    let z1 := index_mut_back i9
    ok (cont (iter1, z1))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop 3:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Rotation.apply_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.I128)
  (t : Std.Usize) (v : Slice Std.I64) (alpha : Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, z1) => latent.rotation.Rotation.apply_loop1_loop1.body t v
      alpha iter1 z1)
    (iter, z)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop body 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.rotation.Rotation.apply_loop1.body
  (self : latent.rotation.Rotation)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (z : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done z)
  | some t =>
    let v ← latent.rotation.Rotation.reflection self t
    let i := Slice.len v
    let dot ←
      latent.rotation.Rotation.apply_loop1_loop0
        { start := 0#usize, «end» := i } z t v 0#i128
    let i1 ← lift (core.num.I128.wrapping_add dot dot)
    let i2 ← 1#i128 <<< 40#i32
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        self.squares t
    let alpha ← glaze.fixed.mul_div i1 i2 i3
    let i4 := Slice.len v
    let z1 ←
      latent.rotation.Rotation.apply_loop1_loop1
        { start := 0#usize, «end» := i4 } z t v alpha
    ok (cont (iter1, z1))

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]: loop 1:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
@[rust_loop]
def _root_.pingo.latent.rotation.Rotation.apply_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (self : latent.rotation.Rotation) (z : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, z1) => latent.rotation.Rotation.apply_loop1.body self iter1
      z1)
    (iter, z)

/-- [pingo::latent::rotation::{pingo::latent::rotation::Rotation}::apply]:
    Source: 'glaze/shared/src/latent/rotation.rs' -/
def _root_.pingo.latent.rotation.Rotation.apply
  (self : latent.rotation.Rotation) (y : Slice Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let z := alloc.vec.Vec.with_capacity Std.I128 params.DIM
  let (self1, z1) ←
    latent.rotation.Rotation.apply_loop0
      { start := 0#usize, «end» := params.DIM } self y z
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := params.DIM }
  latent.rotation.Rotation.apply_loop1 iter self1 z1

end pingo
