-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.GaussTables
import Rust.MoulinCore.Funs.Secret
import Rust.MoulinCore.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::gauss::scan::BIAS]
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.gauss.scan.BIAS : Std.U64 := 256#u64

/-- [moulin_core::gauss::scan::BITS]
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.gauss.scan.BITS : Result Std.Usize := 128#usize * 4#usize

/-- [moulin_core::gauss::scan::PLACES]
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.gauss.scan.PLACES : Result Std.Usize := 32#usize * 4#usize

/-- [moulin_core::gauss::scan::BELOW]
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.gauss.scan.BELOW : Result Std.Usize := do
  let i ← gauss.scan.PLACES
  17#usize * i

/-- [moulin_core::gauss::scan::place_at]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.place_at (place : Std.Usize) : Result Std.Usize := do
  let i ← place % 2#usize
  let i1 ← 64#usize * i
  let i2 ← place / 2#usize
  let i3 ← i2 % 8#usize
  let i4 ← 8#usize * i3
  let i5 ← i1 + i4
  let i6 ← place / 16#usize
  let i7 ← 4#usize * i6
  i5 + i7

/-- [moulin_core::gauss::scan::addresses]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.addresses_loop.body
  (c : Slice Std.U128) (first : Std.Usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← first + i
    let i2 := Slice.len c
    let v ←
      if i1 < i2
      then
        do
        let i3 ← first + i
        let i4 ← Slice.index_usize c i3
        let i5 ← 2#u128 * i4
        let i6 ← 4#usize * place
        let i7 ← i5 >>> i6
        ok (i7 &&& 15#u128)
      else ok 0#u128
    let i3 ← lift (UScalar.cast .Usize v)
    let i4 ← gauss.scan.PLACES
    let i5 ← i4 * i3
    let i6 ← gauss.scan.place_at place
    let i7 ← i5 + i6
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← 16#usize * i
    let i10 ← i8 <<< i9
    let word1 ← word + i10
    ok (cont (iter1, word1))

/-- [moulin_core::gauss::scan::addresses]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.addresses_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice Std.U128)
  (first : Std.Usize) (place : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => gauss.scan.addresses_loop.body c first place iter1
      word1)
    (iter, word)

/-- [moulin_core::gauss::scan::addresses]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.addresses
  (c : Slice Std.U128) (first : Std.Usize) (place : Std.Usize) :
  Result Std.U64
  := do
  gauss.scan.addresses_loop { start := 0#usize, «end» := 4#usize } c first
    place 0#u64

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Table}::new]: loop body 1:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.Table.new_loop0_loop0.body
  (c : Slice Std.U128) (first : Std.Usize)
  (digits : alloc.vec.Vec (Array Std.U64 2#usize)) (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U64 2#usize)) × Std.Usize)
    (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  if place < 32#usize
  then
    let i ← Slice.index_usize c first
    let i1 ← 2#u128 * i
    let i2 ← 4#usize * place
    let i3 ← i1 >>> i2
    if i3 != 0#u128
    then
      let i4 ← gauss.scan.addresses c first place
      let i5 ← first + 4#usize
      let i6 ← gauss.scan.addresses c i5 place
      let digits1 ←
        alloc.vec.Vec.push digits (Array.make 2#usize [ i4, i6 ] : Array
          Std.U64 2#usize)
      let place1 ← place + 1#usize
      ok (cont (digits1, place1))
    else ok (done digits)
  else ok (done digits)

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Table}::new]: loop 1:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.Table.new_loop0_loop0
  (c : Slice Std.U128) (first : Std.Usize)
  (digits : alloc.vec.Vec (Array Std.U64 2#usize)) (place : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (digits1, place1) => gauss.scan.Table.new_loop0_loop0.body c first
      digits1 place1)
    (digits, place)

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Table}::new]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.Table.new_loop0.body
  (c : Slice Std.U128)
  (eights : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize)))
  (first : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize)))
    × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize))))
  := do
  let i := Slice.len c
  if first < i
  then
    let digits ←
      gauss.scan.Table.new_loop0_loop0 c first (alloc.vec.Vec.new (Array
        Std.U64 2#usize)) 0#usize
    let eights1 ← alloc.vec.Vec.push eights digits
    let first1 ← first + 8#usize
    ok (cont (eights1, first1))
  else ok (done eights)

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Table}::new]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.Table.new_loop0
  (c : Slice Std.U128)
  (eights : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize)))
  (first : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  loop
    (fun (eights1, first1) => gauss.scan.Table.new_loop0.body c eights1 first1)
    (eights, first)

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Table}::new]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.Table.new (c : Slice Std.U128) : Result gauss.scan.Table := do
  let eights ←
    gauss.scan.Table.new_loop0 c (alloc.vec.Vec.new (alloc.vec.Vec (Array
      Std.U64 2#usize))) 0#usize
  ok eights

/-- [moulin_core::gauss::scan::wide]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.wide : Result gauss.scan.Table := do
  let s ← lift (Array.to_slice gauss.tables.WIDE)
  gauss.scan.Table.new s

/-- [moulin_core::gauss::scan::step]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.step_loop.body
  (GAP : Std.Usize) (SHIFT : Std.U32) {COUNT : Std.Usize} (low : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 COUNT) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    COUNT)) (Array Std.U64 COUNT))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some pair =>
    let i ← pair / GAP
    let i1 ← i * 2#usize
    let i2 ← i1 * GAP
    let i3 ← pair % GAP
    let i4 ← i2 + i3
    let a ← Array.index_usize words i4
    let i5 ← i4 + GAP
    let b ← Array.index_usize words i5
    if SHIFT >= 16#u32
    then
      let i6 ← lift (a &&& low)
      let i7 ← b <<< SHIFT
      let i8 ← lift (~~~ low)
      let i9 ← lift (i7 &&& i8)
      let i10 ← lift (i6 ||| i9)
      let words1 ← Array.update words i4 i10
      let i11 ← a >>> SHIFT
      let i12 ← lift (i11 &&& low)
      let i13 ← lift (~~~ low)
      let i14 ← lift (b &&& i13)
      let i15 ← i4 + GAP
      let i16 ← lift (i12 ||| i14)
      let a1 ← Array.update words1 i15 i16
      ok (cont (iter1, a1))
    else
      let i6 ← a >>> SHIFT
      let i7 ← lift (i6 ^^^ b)
      let moved ← lift (i7 &&& low)
      let i8 ← moved <<< SHIFT
      let i9 ← lift (a ^^^ i8)
      let words1 ← Array.update words i4 i9
      let i10 ← i4 + GAP
      let i11 ← lift (b ^^^ moved)
      let a1 ← Array.update words1 i10 i11
      ok (cont (iter1, a1))

/-- [moulin_core::gauss::scan::step]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.step_loop
  (GAP : Std.Usize) (SHIFT : Std.U32) {COUNT : Std.Usize}
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 COUNT)
  (low : Std.U64) :
  Result (Array Std.U64 COUNT)
  := do
  loop
    (fun (iter1, words1) => gauss.scan.step_loop.body GAP SHIFT low iter1
      words1)
    (iter, words)

/-- [moulin_core::gauss::scan::step]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.step
  (GAP : Std.Usize) (SHIFT : Std.U32) {COUNT : Std.Usize}
  (words : Array Std.U64 COUNT) :
  Result (Array Std.U64 COUNT)
  := do
  let i ← 1#u64 <<< SHIFT
  let i1 ← i + 1#u64
  let low ← core.num.U64.MAX / i1
  let i2 ← COUNT / 2#usize
  gauss.scan.step_loop GAP SHIFT { start := 0#usize, «end» := i2 } words low

/-- [moulin_core::gauss::scan::eight]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.eight_loop.body
  (GAP : Std.Usize) (bits : Array Std.U64 512#usize) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← GAP * i
    let i2 ← first + i1
    let i3 ← Array.index_usize bits i2
    let a ← Array.update words i i3
    ok (cont (iter1, a))

/-- [moulin_core::gauss::scan::eight]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.eight_loop
  (GAP : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : Array Std.U64 512#usize) (first : Std.Usize)
  (words : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, words1) => gauss.scan.eight_loop.body GAP bits first iter1
      words1)
    (iter, words)

/-- [moulin_core::gauss::scan::eight]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.eight
  (GAP : Std.Usize) (bits : Array Std.U64 512#usize) (first : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let words := Array.repeat 8#usize 0#u64
  gauss.scan.eight_loop GAP { start := 0#usize, «end» := 8#usize } bits first
    words

/-- [moulin_core::gauss::scan::put]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.put_loop.body
  (GAP : Std.Usize) {COUNT : Std.Usize} (first : Std.Usize)
  (words : Array Std.U64 COUNT) (iter : core.ops.range.Range Std.Usize)
  (bits : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize)) (Array Std.U64 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ← Array.index_usize words i
    let i2 ← GAP * i
    let i3 ← first + i2
    let a ← Array.update bits i3 i1
    ok (cont (iter1, a))

/-- [moulin_core::gauss::scan::put]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.put_loop
  (GAP : Std.Usize) {COUNT : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (bits : Array Std.U64 512#usize) (first : Std.Usize)
  (words : Array Std.U64 COUNT) :
  Result (Array Std.U64 512#usize)
  := do
  loop
    (fun (iter1, bits1) => gauss.scan.put_loop.body GAP first words iter1
      bits1)
    (iter, bits)

/-- [moulin_core::gauss::scan::put]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.put
  (GAP : Std.Usize) {COUNT : Std.Usize} (bits : Array Std.U64 512#usize)
  (first : Std.Usize) (words : Array Std.U64 COUNT) :
  Result (Array Std.U64 512#usize)
  := do
  gauss.scan.put_loop GAP { start := 0#usize, «end» := COUNT } bits first words

/-- [moulin_core::gauss::scan::two]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.two
  (low : Std.U64) (high : Std.U64) : Result (Array Std.U64 5#usize) := do
  let i ← lift (low ||| high)
  let i1 ← lift (~~~ i)
  let i2 ← lift (~~~ high)
  let i3 ← lift (low &&& high)
  let i4 ← lift (~~~ i3)
  ok (Array.make 5#usize [ 0#u64, i1, i2, i4, core.num.U64.MAX ])

/-- [moulin_core::gauss::scan::digit]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.digit_loop.body
  («at» : Std.Usize) (low : Array Std.U64 5#usize)
  (high : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (below : Array Std.U64 2176#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2176#usize)) (Array Std.U64 2176#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some v =>
    let i ← v / 4#usize
    let i1 ← Array.index_usize high i
    let i2 ← v / 4#usize
    let i3 ← i2 + 1#usize
    let i4 ← Array.index_usize high i3
    let i5 ← v % 4#usize
    let i6 ← Array.index_usize low i5
    let i7 ← lift (i4 &&& i6)
    let i8 ← gauss.scan.PLACES
    let i9 ← i8 * v
    let i10 ← i9 + «at»
    let i11 ← lift (i1 ||| i7)
    let a ← Array.update below i10 i11
    ok (cont (iter1, a))

/-- [moulin_core::gauss::scan::digit]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.digit_loop
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize)
  («at» : Std.Usize) (low : Array Std.U64 5#usize)
  (high : Array Std.U64 5#usize) :
  Result (Array Std.U64 2176#usize)
  := do
  loop
    (fun (iter1, below1) => gauss.scan.digit_loop.body «at» low high iter1
      below1)
    (iter, below)

/-- [moulin_core::gauss::scan::digit]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.digit
  (below : Array Std.U64 2176#usize) («at» : Std.Usize) (a : Std.U64)
  (b : Std.U64) (c : Std.U64) (d : Std.U64) :
  Result (Array Std.U64 2176#usize)
  := do
  let low ← gauss.scan.two a b
  let high ← gauss.scan.two c d
  gauss.scan.digit_loop { start := 1#usize, «end» := 16#usize } below «at» low
    high

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Scan}::new]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.Scan.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2176#usize)) (Array Std.U64 2176#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some «at» =>
    let a ← Array.update below «at» core.num.U64.MAX
    ok (cont (iter1, a))

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Scan}::new]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.Scan.new_loop
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize) :
  Result (Array Std.U64 2176#usize)
  := do
  loop
    (fun (iter1, below1) => gauss.scan.Scan.new_loop.body iter1 below1)
    (iter, below)

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Scan}::new]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.Scan.new (streams : hash.Four) : Result gauss.scan.Scan := do
  let _ ← gauss.scan.wide
  let below := Array.repeat 2176#usize 0#u64
  let i ← gauss.scan.PLACES
  let i1 ← 16#usize * i
  let i2 ← gauss.scan.BELOW
  let below1 ← gauss.scan.Scan.new_loop { start := i1, «end» := i2 } below
  let a := Array.repeat 512#usize 0#u64
  let s ←
    secret.Secret.new (Array.Insts.Moulin_coreSecretWipe 512#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let s1 ←
    secret.Secret.new (Array.Insts.Moulin_coreSecretWipe 2176#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) below1
  ok { streams, room := { bits := s, below := s1 }, «at» := 64#usize }

/-- [moulin_core::gauss::scan::signed]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.signed_loop.body
  (sign : Std.U64) (size : Array (Array Std.U64 4#usize) 8#usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 16#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize) × Std.U64) ((Array Std.U64 16#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, carry))
  | some i =>
    let a ← Array.index_usize size i
    let i1 ← Array.index_usize a j
    let flipped ← lift (i1 ^^^ sign)
    let i2 ← lift (flipped ^^^ carry)
    let a1 ← Array.update words i i2
    let carry1 ← lift (carry &&& flipped)
    ok (cont (iter1, a1, carry1))

/-- [moulin_core::gauss::scan::signed]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.signed_loop
  (iter : core.ops.range.Range Std.Usize) (sign : Std.U64)
  (size : Array (Array Std.U64 4#usize) 8#usize) (j : Std.Usize)
  (words : Array Std.U64 16#usize) (carry : Std.U64) :
  Result ((Array Std.U64 16#usize) × Std.U64)
  := do
  loop
    (fun (iter1, words1, carry1) => gauss.scan.signed_loop.body sign size j
      iter1 words1 carry1)
    (iter, words, carry)

/-- [moulin_core::gauss::scan::signed]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.signed
  (sign : Std.U64) (size : Array (Array Std.U64 4#usize) 8#usize)
  (j : Std.Usize) :
  Result (Array Std.U64 16#usize)
  := do
  let words := Array.repeat 16#usize 0#u64
  let (words1, carry) ←
    gauss.scan.signed_loop { start := 0#usize, «end» := 8#usize } sign size j
      words sign
  let i ← lift (sign ^^^ carry)
  let i1 ← lift (~~~ i)
  Array.update words1 8#usize i1

/-- [moulin_core::gauss::scan::values]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.values_loop.body
  (size : Array (Array Std.U64 4#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize)) (Array Std.U64 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some j =>
    let i ← Array.index_usize bits j
    let words ← gauss.scan.signed i size j
    let words1 ← gauss.scan.step 8#usize 8#u32 words
    let words2 ← gauss.scan.step 4#usize 4#u32 words1
    let words3 ← gauss.scan.step 2#usize 2#u32 words2
    let words4 ← gauss.scan.step 1#usize 1#u32 words3
    let bits1 ← gauss.scan.put 4#usize bits j words4
    ok (cont (iter1, bits1))

/-- [moulin_core::gauss::scan::values]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.values_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize)
  (size : Array (Array Std.U64 4#usize) 8#usize) :
  Result (Array Std.U64 512#usize)
  := do
  loop
    (fun (iter1, bits1) => gauss.scan.values_loop.body size iter1 bits1)
    (iter, bits)

/-- [moulin_core::gauss::scan::values]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.values
  (bits : Array Std.U64 512#usize)
  (size : Array (Array Std.U64 4#usize) 8#usize) :
  Result (Array Std.U64 512#usize)
  := do
  gauss.scan.values_loop { start := 0#usize, «end» := 4#usize } bits size

/-- [moulin_core::gauss::scan::xor]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.xor
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [moulin_core::gauss::scan::carried]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.carried_loop.body
  (last : Std.Usize) (draws : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (size : Array (Array Std.U64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 8#usize)) (Array (Array Std.U64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some bit =>
    let i ← 1#usize <<< bit
    let i1 ← last % i
    if i1 = 0#usize
    then
      let a ← Array.index_usize size bit
      let a1 ← gauss.scan.xor a draws
      let a2 ← Array.update size bit a1
      ok (cont (iter1, a2))
    else ok (cont (iter1, size))

/-- [moulin_core::gauss::scan::carried]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.carried_loop
  (iter : core.ops.range.Range Std.Usize)
  (size : Array (Array Std.U64 4#usize) 8#usize) (last : Std.Usize)
  (draws : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, size1) => gauss.scan.carried_loop.body last draws iter1 size1)
    (iter, size)

/-- [moulin_core::gauss::scan::carried]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.carried
  (size : Array (Array Std.U64 4#usize) 8#usize) (last : Std.Usize)
  (draws : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  gauss.scan.carried_loop { start := 3#usize, «end» := 8#usize } size last
    draws

/-- [moulin_core::gauss::scan::and]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.and
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i &&& i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 &&& i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 &&& i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 &&& i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [moulin_core::gauss::scan::row]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.row
  (below : Array Std.U64 2176#usize) («at» : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize below «at»
  let i1 ← «at» + 1#usize
  let i2 ← Array.index_usize below i1
  let i3 ← «at» + 2#usize
  let i4 ← Array.index_usize below i3
  let i5 ← «at» + 3#usize
  let i6 ← Array.index_usize below i5
  ok (Array.make 4#usize [ i, i2, i4, i6 ])

/-- [moulin_core::gauss::scan::ended]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.ended_loop.body
  (below : Array Std.U64 2176#usize) (iter : core.ops.range.Range Std.Usize)
  (ended : Array (Array Std.U64 4#usize) 33#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 33#usize)) (Array (Array Std.U64 4#usize) 33#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ended)
  | some down =>
    let place ← 31#usize - down
    let i ← place + 1#usize
    let a ← Array.index_usize ended i
    let i1 ← gauss.scan.place_at place
    let i2 ← gauss.scan.PLACES
    let i3 ← i2 + i1
    let a1 ← gauss.scan.row below i3
    let a2 ← gauss.scan.and a a1
    let a3 ← Array.update ended place a2
    ok (cont (iter1, a3))

/-- [moulin_core::gauss::scan::ended]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.ended_loop
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize)
  (ended : Array (Array Std.U64 4#usize) 33#usize) :
  Result (Array (Array Std.U64 4#usize) 33#usize)
  := do
  loop
    (fun (iter1, ended1) => gauss.scan.ended_loop.body below iter1 ended1)
    (iter, ended)

/-- [moulin_core::gauss::scan::ended]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.ended
  (below : Array Std.U64 2176#usize) :
  Result (Array (Array Std.U64 4#usize) 33#usize)
  := do
  let a := Array.repeat 4#usize core.num.U64.MAX
  let ended := Array.repeat 33#usize a
  gauss.scan.ended_loop { start := 0#usize, «end» := 32#usize } below ended

/-- [moulin_core::gauss::scan::or]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.or
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ||| i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ||| i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ||| i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [moulin_core::gauss::scan::one_more]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.one_more_loop.body
  (digits : Array Std.U64 2#usize) (below : Array Std.U64 2176#usize)
  (iter : core.ops.range.Range Std.Usize)
  (less : Array (Array Std.U64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 8#usize)) (Array (Array Std.U64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done less)
  | some i =>
    let i1 ← i / 4#usize
    let i2 ← Array.index_usize digits i1
    let i3 ← i % 4#usize
    let i4 ← 16#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .Usize i5)
    let i7 ← gauss.scan.PLACES
    let i8 ← 16#usize * i7
    let i9 ← i8 - 4#usize
    let «at» ← lift (i6 &&& i9)
    let a ← gauss.scan.row below «at»
    let i10 ← gauss.scan.PLACES
    let i11 ← «at» + i10
    let a1 ← gauss.scan.row below i11
    let a2 ← Array.index_usize less i
    let a3 ← gauss.scan.and a1 a2
    let a4 ← gauss.scan.or a a3
    let a5 ← Array.update less i a4
    ok (cont (iter1, a5))

/-- [moulin_core::gauss::scan::one_more]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.one_more_loop
  (iter : core.ops.range.Range Std.Usize)
  (less : Array (Array Std.U64 4#usize) 8#usize)
  (digits : Array Std.U64 2#usize) (below : Array Std.U64 2176#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, less1) => gauss.scan.one_more_loop.body digits below iter1
      less1)
    (iter, less)

/-- [moulin_core::gauss::scan::one_more]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.one_more
  (less : Array (Array Std.U64 4#usize) 8#usize)
  (digits : Array Std.U64 2#usize) (below : Array Std.U64 2176#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  gauss.scan.one_more_loop { start := 0#usize, «end» := 8#usize } less digits
    below

/-- [moulin_core::gauss::scan::below_eight]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.below_eight_loop.body
  (eight : Slice (Array Std.U64 2#usize)) (below : Array Std.U64 2176#usize)
  (iter : core.ops.range.Range Std.Usize)
  (less : Array (Array Std.U64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 8#usize)) (Array (Array Std.U64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done less)
  | some place =>
    let a ← Slice.index_usize eight place
    let less1 ← gauss.scan.one_more less a below
    ok (cont (iter1, less1))

/-- [moulin_core::gauss::scan::below_eight]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.below_eight_loop
  (iter : core.ops.range.Range Std.Usize)
  (eight : Slice (Array Std.U64 2#usize)) (below : Array Std.U64 2176#usize)
  (less : Array (Array Std.U64 4#usize) 8#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, less1) => gauss.scan.below_eight_loop.body eight below iter1
      less1)
    (iter, less)

/-- [moulin_core::gauss::scan::below_eight]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.below_eight
  (eight : Slice (Array Std.U64 2#usize)) (below : Array Std.U64 2176#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  let a := Array.repeat 4#usize 0#u64
  let less := Array.repeat 8#usize a
  let i := Slice.len eight
  gauss.scan.below_eight_loop { start := 0#usize, «end» := i } eight below less

/-- [moulin_core::gauss::scan::sizes]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.sizes_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize)))
  (below : Array Std.U64 2176#usize)
  (ended : Array (Array Std.U64 4#usize) 33#usize)
  (iter : core.ops.range.Range Std.Usize)
  (size : Array (Array Std.U64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 8#usize)) (Array (Array Std.U64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some number =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U64 2#usize))) v number
    let s := alloc.vec.Vec.deref v1
    let less ← gauss.scan.below_eight s below
    let a ← Array.index_usize less 3#usize
    let a1 ← Array.index_usize less 7#usize
    let fourth ← gauss.scan.xor a a1
    let a2 ← Array.index_usize less 1#usize
    let a3 ← Array.index_usize less 5#usize
    let a4 ← gauss.scan.xor a2 a3
    let second ← gauss.scan.xor a4 fourth
    let a5 ← Array.index_usize less 0#usize
    let a6 ← Array.index_usize less 2#usize
    let a7 ← gauss.scan.xor a5 a6
    let a8 ← Array.index_usize less 4#usize
    let a9 ← Array.index_usize less 6#usize
    let a10 ← gauss.scan.xor a8 a9
    let a11 ← gauss.scan.xor a7 a10
    let first ← gauss.scan.xor a11 second
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U64 2#usize))) v number
    let i := alloc.vec.Vec.len v2
    let ended1 ← Array.index_usize ended i
    let a12 ← Array.index_usize size 0#usize
    let a13 ← gauss.scan.and first ended1
    let a14 ← gauss.scan.xor a12 a13
    let size1 ← Array.update size 0#usize a14
    let a15 ← Array.index_usize size1 1#usize
    let a16 ← gauss.scan.and second ended1
    let a17 ← gauss.scan.xor a15 a16
    let size2 ← Array.update size1 1#usize a17
    let a18 ← Array.index_usize size2 2#usize
    let a19 ← gauss.scan.and fourth ended1
    let a20 ← gauss.scan.xor a18 a19
    let size3 ← Array.update size2 2#usize a20
    let i1 ← number + 1#usize
    let i2 ← 8#usize * i1
    let a21 ← Array.index_usize less 7#usize
    let a22 ← gauss.scan.and a21 ended1
    let size4 ← gauss.scan.carried size3 i2 a22
    ok (cont (iter1, size4))

/-- [moulin_core::gauss::scan::sizes]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.sizes_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize)))
  (below : Array Std.U64 2176#usize)
  (ended : Array (Array Std.U64 4#usize) 33#usize)
  (size : Array (Array Std.U64 4#usize) 8#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, size1) => gauss.scan.sizes_loop.body v below ended iter1
      size1)
    (iter, size)

/-- [moulin_core::gauss::scan::sizes]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.sizes
  (table : gauss.scan.Table) (below : Array Std.U64 2176#usize) :
  Result (Array (Array Std.U64 4#usize) 8#usize)
  := do
  let ended ← gauss.scan.ended below
  let a := Array.repeat 4#usize 0#u64
  let size := Array.repeat 8#usize a
  let i := alloc.vec.Vec.len table
  gauss.scan.sizes_loop { start := 0#usize, «end» := i } table below ended size

/-- [moulin_core::gauss::scan::bytes]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.bytes_loop.body
  (block : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : Array Std.U64 512#usize) (below : Array Std.U64 2176#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize) × (Array Std.U64 2176#usize)) ((Array Std.U64 512#usize) ×
    (Array Std.U64 2176#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, below))
  | some x =>
    let i ← 64#usize * block
    let i1 ← i + x
    let words ← gauss.scan.eight 8#usize bits i1
    let words1 ← gauss.scan.step 4#usize 4#u32 words
    let words2 ← gauss.scan.step 2#usize 2#u32 words1
    let words3 ← gauss.scan.step 1#usize 1#u32 words2
    let i2 ← 8#usize * block
    let i3 ← i2 + x
    let i4 ← Array.index_usize words3 0#usize
    let i5 ← Array.index_usize words3 1#usize
    let i6 ← Array.index_usize words3 2#usize
    let i7 ← Array.index_usize words3 3#usize
    let below1 ← gauss.scan.digit below i3 i4 i5 i6 i7
    let i8 ← 8#usize * block
    let i9 ← i8 + x
    let i10 ← i9 + 64#usize
    let i11 ← Array.index_usize words3 4#usize
    let i12 ← Array.index_usize words3 5#usize
    let i13 ← Array.index_usize words3 6#usize
    let i14 ← Array.index_usize words3 7#usize
    let below2 ← gauss.scan.digit below1 i10 i11 i12 i13 i14
    let i15 ← Array.index_usize words3 0#usize
    let i16 ← 64#usize * block
    let i17 ← i16 + x
    let a ← Array.update bits i17 i15
    ok (cont (iter1, a, below2))

/-- [moulin_core::gauss::scan::bytes]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize)
  (below : Array Std.U64 2176#usize) (block : Std.Usize) :
  Result ((Array Std.U64 512#usize) × (Array Std.U64 2176#usize))
  := do
  loop
    (fun (iter1, bits1, below1) => gauss.scan.bytes_loop.body block iter1 bits1
      below1)
    (iter, bits, below)

/-- [moulin_core::gauss::scan::bytes]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.bytes
  (bits : Array Std.U64 512#usize) (below : Array Std.U64 2176#usize)
  (block : Std.Usize) :
  Result ((Array Std.U64 512#usize) × (Array Std.U64 2176#usize))
  := do
  gauss.scan.bytes_loop { start := 0#usize, «end» := 8#usize } bits below block

/-- [moulin_core::gauss::scan::digits]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.digits_loop0.body
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize)) (Array Std.U64 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some x =>
    let words ← gauss.scan.eight 64#usize bits x
    let words1 ← gauss.scan.step 4#usize 32#u32 words
    let words2 ← gauss.scan.step 2#usize 16#u32 words1
    let words3 ← gauss.scan.step 1#usize 8#u32 words2
    let bits1 ← gauss.scan.put 64#usize bits x words3
    ok (cont (iter1, bits1))

/-- [moulin_core::gauss::scan::digits]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.digits_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize) :
  Result (Array Std.U64 512#usize)
  := do
  loop
    (fun (iter1, bits1) => gauss.scan.digits_loop0.body iter1 bits1)
    (iter, bits)

/-- [moulin_core::gauss::scan::digits]: loop body 1:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.digits_loop1.body
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize)
  (below : Array Std.U64 2176#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize) × (Array Std.U64 2176#usize)) ((Array Std.U64 512#usize) ×
    (Array Std.U64 2176#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, below))
  | some block =>
    let (bits1, below1) ← gauss.scan.bytes bits below block
    ok (cont (iter1, bits1, below1))

/-- [moulin_core::gauss::scan::digits]: loop 1:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.digits_loop1
  (iter : core.ops.range.Range Std.Usize) (bits : Array Std.U64 512#usize)
  (below : Array Std.U64 2176#usize) :
  Result ((Array Std.U64 512#usize) × (Array Std.U64 2176#usize))
  := do
  loop
    (fun (iter1, bits1, below1) => gauss.scan.digits_loop1.body iter1 bits1
      below1)
    (iter, bits, below)

/-- [moulin_core::gauss::scan::digits]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.digits
  (bits : Array Std.U64 512#usize) (below : Array Std.U64 2176#usize) :
  Result ((Array Std.U64 512#usize) × (Array Std.U64 2176#usize))
  := do
  let bits1 ←
    gauss.scan.digits_loop0 { start := 0#usize, «end» := 64#usize } bits
  gauss.scan.digits_loop1 { start := 0#usize, «end» := 8#usize } bits1 below

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Scan}::scan]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.Scan.scan
  (self : gauss.scan.Scan) : Result gauss.scan.Scan := do
  let (a, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.bits
  let (a1, deref_mut_back1) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 2176#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.below
  let (a2, a3) ← gauss.scan.digits a a1
  let t ← gauss.scan.wide
  let s := deref_mut_back1 a3
  let a4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_coreSecretWipe 2176#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s
  let size ← gauss.scan.sizes t a4
  let s1 := deref_mut_back a2
  let (a5, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s1
  let a6 ← gauss.scan.values a5 size
  let s2 := deref_mut_back2 a6
  ok { self with room := { bits := s2, below := s }, «at» := 0#usize }

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Scan}::refill]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.Scan.refill
  (self : gauss.scan.Scan) : Result gauss.scan.Scan := do
  let (a, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.bits
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a ()
  let (f, s1) ← hash.Four.words self.streams s
  let a1 := index_mut_back s1
  let s2 := deref_mut_back a1
  gauss.scan.Scan.scan
    { self with streams := f, room := { self.room with bits := s2 } }

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::Scan}::next]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.Scan.next
  (self : gauss.scan.Scan) :
  Result ((Array Std.U64 4#usize) × gauss.scan.Scan)
  := do
  let self1 ←
    if self.at = 64#usize
    then gauss.scan.Scan.refill self
    else ok self
  let bits ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self1.room.bits
  let i ← self1.at % 16#usize
  let «at» ← 4#usize * i
  let i1 ← self1.at / 16#usize
  let i2 ← i1 % 4#usize
  let field1 ← i2 * 16#usize
  let i3 ← Array.index_usize bits «at»
  let i4 ← i3 >>> field1
  let i5 ← lift (i4 &&& 511#u64)
  let i6 ← «at» + 1#usize
  let i7 ← Array.index_usize bits i6
  let i8 ← i7 >>> field1
  let i9 ← lift (i8 &&& 511#u64)
  let i10 ← «at» + 2#usize
  let i11 ← Array.index_usize bits i10
  let i12 ← i11 >>> field1
  let i13 ← lift (i12 &&& 511#u64)
  let i14 ← «at» + 3#usize
  let i15 ← Array.index_usize bits i14
  let i16 ← i15 >>> field1
  let i17 ← lift (i16 &&& 511#u64)
  let i18 ← self1.at + 1#usize
  ok (Array.make 4#usize [ i5, i9, i13, i17 ], { self1 with «at» := i18 })

/-- [moulin_core::gauss::scan::small]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.small : Result gauss.scan.Table := do
  let s ← lift (Array.to_slice gauss.tables.SMALL)
  gauss.scan.Table.new s

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::SmallScan}::new]: loop body 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.scan.SmallScan.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2176#usize)) (Array Std.U64 2176#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some «at» =>
    let a ← Array.update below «at» core.num.U64.MAX
    ok (cont (iter1, a))

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::SmallScan}::new]: loop 0:
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.scan.SmallScan.new_loop
  (iter : core.ops.range.Range Std.Usize) (below : Array Std.U64 2176#usize) :
  Result (Array Std.U64 2176#usize)
  := do
  loop
    (fun (iter1, below1) => gauss.scan.SmallScan.new_loop.body iter1 below1)
    (iter, below)

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::SmallScan}::new]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.SmallScan.new
  (streams : hash.Four) : Result gauss.scan.SmallScan := do
  let below := Array.repeat 2176#usize 0#u64
  let i ← gauss.scan.PLACES
  let i1 ← 16#usize * i
  let i2 ← gauss.scan.BELOW
  let below1 ← gauss.scan.SmallScan.new_loop { start := i1, «end» := i2 } below
  let a := Array.repeat 512#usize 0#u64
  let s ←
    secret.Secret.new (Array.Insts.Moulin_coreSecretWipe 512#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let s1 ←
    secret.Secret.new (Array.Insts.Moulin_coreSecretWipe 2176#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) below1
  ok { streams, room := { bits := s, below := s1 }, «at» := 64#usize }

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::SmallScan}::refill]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.SmallScan.refill
  (self : gauss.scan.SmallScan) : Result gauss.scan.SmallScan := do
  let (a, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.bits
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a ()
  let (f, s1) ← hash.Four.words self.streams s
  let a1 := index_mut_back s1
  let s2 := deref_mut_back a1
  let (a2, deref_mut_back1) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s2
  let (a3, deref_mut_back2) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 2176#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.room.below
  let (a4, a5) ← gauss.scan.digits a2 a3
  let t ← gauss.scan.small
  let s3 := deref_mut_back2 a5
  let a6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_coreSecretWipe 2176#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s3
  let size ← gauss.scan.sizes t a6
  let s4 := deref_mut_back1 a4
  let (a7, deref_mut_back3) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) s4
  let a8 ← gauss.scan.values a7 size
  let s5 := deref_mut_back3 a8
  ok { streams := f, room := { bits := s5, below := s3 }, «at» := 0#usize }

/-- [moulin_core::gauss::scan::{moulin_core::gauss::scan::SmallScan}::next]:
    Source: 'moulin/core/src/gauss/scan.rs' -/
def _root_.moulin_core.gauss.scan.SmallScan.next
  (self : gauss.scan.SmallScan) :
  Result ((Array Std.U64 4#usize) × gauss.scan.SmallScan)
  := do
  let self1 ←
    if self.at = 64#usize
    then gauss.scan.SmallScan.refill self
    else ok self
  let bits ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (Array.Insts.Moulin_coreSecretWipe 512#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self1.room.bits
  let i ← self1.at % 16#usize
  let «at» ← 4#usize * i
  let i1 ← self1.at / 16#usize
  let i2 ← i1 % 4#usize
  let field1 ← i2 * 16#usize
  let i3 ← Array.index_usize bits «at»
  let i4 ← i3 >>> field1
  let i5 ← lift (i4 &&& 511#u64)
  let i6 ← «at» + 1#usize
  let i7 ← Array.index_usize bits i6
  let i8 ← i7 >>> field1
  let i9 ← lift (i8 &&& 511#u64)
  let i10 ← «at» + 2#usize
  let i11 ← Array.index_usize bits i10
  let i12 ← i11 >>> field1
  let i13 ← lift (i12 &&& 511#u64)
  let i14 ← «at» + 3#usize
  let i15 ← Array.index_usize bits i14
  let i16 ← i15 >>> field1
  let i17 ← lift (i16 &&& 511#u64)
  let i18 ← self1.at + 1#usize
  ok (Array.make 4#usize [ i5, i9, i13, i17 ], { self1 with «at» := i18 })

end moulin_core
