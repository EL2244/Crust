-- Written by code/translate.sh from the crate gauss. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gauss.Types
import Rust.Gauss.Models
import Rust.Gauss.Funs.Weights
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gauss

variable [X : Ext]

/-- [gauss::width::bit]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.bit (x : Std.U128) (b : Std.Usize) : Result Std.U8 := do
  let i ← x >>> b
  let i1 ← lift (i &&& 1#u128)
  ok (UScalar.cast .U8 i1)

/-- [gauss::width::row]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.row_loop.body
  (entry : Array Std.U128 256#usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some k =>
    let i ← 4#usize * k
    let i1 ← Array.index_usize entry i
    let i2 ← width.bit i1 b
    let i3 ← 4#usize * k
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize entry i4
    let i6 ← width.bit i5 b
    let i7 ← 2#u8 * i6
    let i8 ← i2 + i7
    let i9 ← 4#usize * k
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize entry i10
    let i12 ← width.bit i11 b
    let i13 ← 4#u8 * i12
    let i14 ← i8 + i13
    let i15 ← 4#usize * k
    let i16 ← i15 + 3#usize
    let i17 ← Array.index_usize entry i16
    let i18 ← width.bit i17 b
    let i19 ← 8#u8 * i18
    let i20 ← i14 + i19
    let a ← Array.update r k i20
    ok (cont (iter1, a))

/-- [gauss::width::row]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.row_loop
  (iter : core.ops.range.Range Std.Usize) (entry : Array Std.U128 256#usize)
  (b : Std.Usize) (r : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, r1) => width.row_loop.body entry b iter1 r1)
    (iter, r)

/-- [gauss::width::row]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.row
  (entry : Array Std.U128 256#usize) (b : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let r := Array.repeat 64#usize 0#u8
  width.row_loop { start := 0#usize, «end» := 64#usize } entry b r

/-- [gauss::width::CELL]
    Source: 'common/gauss/src/width.rs' -/
@[global_simps, irreducible]
def _root_.gauss.width.CELL : Result Std.U128 := 1#u128 <<< 96#i32

/-- [gauss::width::full]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.full_loop.body
  (n : Array Std.U128 256#usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i ← Array.index_usize a m
    let i1 ← lift (core.convert.num.FromUsizeU8.from i)
    let i2 ← Array.index_usize n i1
    let i3 ← width.CELL
    ok (cont (iter1, all && (i2 = i3)))

/-- [gauss::width::full]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.full_loop
  (iter : core.ops.range.Range Std.Usize) (n : Array Std.U128 256#usize)
  (a : Array Std.U8 256#usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => width.full_loop.body n a iter1 all1)
    (iter, all)

/-- [gauss::width::full]:
    Source: 'common/gauss/src/width.rs' -/
@[reducible]
def _root_.gauss.width.full
  (n : Array Std.U128 256#usize) (large : width.Stack) : Result Bool := do
  width.full_loop { start := 0#usize, «end» := large.len } n large.cells true

/-- [gauss::width::{gauss::width::Stack}::pop]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.Stack.pop (self : width.Stack) : Result (Std.U8 × width.Stack) := do
  let i ← self.len - 1#usize
  let i1 ← Array.index_usize self.cells i
  ok (i1, { self with len := i })

/-- [gauss::width::{gauss::width::Stack}::push]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.Stack.push
  (self : width.Stack) (cell : Std.U8) : Result width.Stack := do
  let a ← Array.update self.cells self.len cell
  let i ← self.len + 1#usize
  ok { cells := a, len := i }

/-- [gauss::width::table]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.table_loop0.body
  (n : Array Std.U128 256#usize) (iter : core.ops.range.Range Std.Usize)
  (entry : Array Std.U128 256#usize) (small : width.Stack)
  (large : width.Stack) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    256#usize) × width.Stack × width.Stack) ((Array Std.U128 256#usize) ×
    width.Stack × width.Stack))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entry, small, large))
  | some i =>
    let i1 ← lift (UScalar.cast .U128 i)
    let (_, index_mut_back) ← Array.index_mut_usize entry i
    let i2 ← i1 <<< 96#i32
    let i3 ← Array.index_usize n i
    let i4 ← width.CELL
    if i3 < i4
    then
      let i5 ← lift (UScalar.cast .U8 i)
      let small1 ← width.Stack.push small i5
      let a := index_mut_back i2
      ok (cont (iter1, a, small1, large))
    else
      let i5 ← lift (UScalar.cast .U8 i)
      let large1 ← width.Stack.push large i5
      let a := index_mut_back i2
      ok (cont (iter1, a, small, large1))

/-- [gauss::width::table]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.table_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Array Std.U128 256#usize)
  (entry : Array Std.U128 256#usize) (small : width.Stack)
  (large : width.Stack) :
  Result ((Array Std.U128 256#usize) × width.Stack × width.Stack)
  := do
  loop
    (fun (iter1, entry1, small1, large1) => width.table_loop0.body n iter1
      entry1 small1 large1)
    (iter, entry, small, large)

/-- [gauss::width::table]: loop body 1:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.table_loop1.body
  (n : Array Std.U128 256#usize) (entry : Array Std.U128 256#usize)
  (small : width.Stack) (large : width.Stack) :
  Result (ControlFlow ((Array Std.U128 256#usize) × (Array Std.U128 256#usize)
    × width.Stack × width.Stack) ((Array Std.U128 256#usize) × (Array Std.U128
    256#usize) × width.Stack))
  := do
  if small.len > 0#usize
  then
    let (i, small1) ← width.Stack.pop small
    let s ← lift (core.convert.num.FromUsizeU8.from i)
    let (k, large1) ← width.Stack.pop large
    let i1 ← lift (core.convert.num.FromUsizeU8.from k)
    let i2 ← Array.index_usize n i1
    let i3 ← Array.index_usize n s
    let i4 ← width.CELL
    let i5 ← i4 - i3
    let rest ← i2 - i5
    let i6 ← Array.index_usize n s
    let i7 ← lift (core.convert.num.FromU128U8.from k)
    let i8 ← i7 <<< 96#i32
    let i9 ← i6 + i8
    let (_, index_mut_back) ← Array.index_mut_usize entry s
    let i10 ← lift (core.convert.num.FromUsizeU8.from k)
    let (_, index_mut_back1) ← Array.index_mut_usize n i10
    let i11 ← width.CELL
    if rest < i11
    then
      let small2 ← width.Stack.push small1 k
      let a := index_mut_back i9
      let a1 := index_mut_back1 rest
      ok (cont (a1, a, small2, large1))
    else
      let large2 ← width.Stack.push large1 k
      let a := index_mut_back i9
      let a1 := index_mut_back1 rest
      ok (cont (a1, a, small1, large2))
  else ok (done (n, entry, large))

/-- [gauss::width::table]: loop 1:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.table_loop1
  (n : Array Std.U128 256#usize) (entry : Array Std.U128 256#usize)
  (small : width.Stack) (large : width.Stack) :
  Result ((Array Std.U128 256#usize) × (Array Std.U128 256#usize) ×
    width.Stack)
  := do
  loop
    (fun (n1, entry1, small1, large1) => width.table_loop1.body n1 entry1
      small1 large1)
    (n, entry, small, large)

/-- [gauss::width::table]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.table
  (n : Array Std.U128 256#usize) : Result (Array Std.U128 256#usize) := do
  let entry := Array.repeat 256#usize 0#u128
  let a := Array.repeat 256#usize 0#u8
  let a1 := Array.repeat 256#usize 0#u8
  let (entry1, small, large) ←
    width.table_loop0 { start := 0#usize, «end» := 256#usize } n entry
      { cells := a, len := 0#usize } { cells := a1, len := 0#usize }
  let (n1, entry2, large1) ← width.table_loop1 n entry1 small large
  let b ← width.full n1 large1
  massert b
  ok entry2

/-- [gauss::width::LEVELS]
    Source: 'common/gauss/src/width.rs' -/
@[global_simps, irreducible] def _root_.gauss.width.LEVELS : Std.Usize := 12#usize

/-- [gauss::width::sums]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.sums_loop.body
  (m : Array Std.U8 12#usize) (iter : core.ops.range.Range Std.Usize)
  (bits : Std.Usize) (most : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U32)
    (Std.Usize × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, most))
  | some l =>
    let i ← Array.index_usize m l
    let i1 ← lift (core.convert.num.FromUsizeU8.from i)
    let bits1 ← bits + i1
    let i2 ← Array.index_usize m l
    let i3 ← lift (core.convert.num.FromU32U8.from i2)
    let i4 ← i3 <<< l
    let most1 ← most + i4
    ok (cont (iter1, bits1, most1))

/-- [gauss::width::sums]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.sums_loop
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U8 12#usize)
  (bits : Std.Usize) (most : Std.U32) :
  Result (Std.Usize × Std.U32)
  := do
  loop
    (fun (iter1, bits1, most1) => width.sums_loop.body m iter1 bits1 most1)
    (iter, bits, most)

/-- [gauss::width::sums]:
    Source: 'common/gauss/src/width.rs' -/
@[reducible]
def _root_.gauss.width.sums (m : Array Std.U8 12#usize) : Result (Std.Usize × Std.U32) := do
  width.sums_loop { start := 0#usize, «end» := width.LEVELS } m 0#usize 0#u32

/-- [gauss::width::THETA]
    Source: 'common/gauss/src/width.rs' -/
@[global_simps, irreducible]
def _root_.gauss.width.THETA : Array Std.U128 11#usize :=
  Array.make 11#usize [
    26000000#u128, 750000#u128, 75000#u128, 15500#u128, 5200#u128, 1950#u128,
    920#u128, 600#u128, 360#u128, 260#u128, 0#u128
    ]

/-- [gauss::width::level_bits]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.level_bits_loop.body
  (num : Std.U128) (den : Std.U128) (step : Std.U128) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← Array.index_usize width.THETA k
  let i1 ← i * step
  let i2 ← i1 * den
  if num < i2
  then let k1 ← k + 1#usize
       ok (cont k1)
  else ok (done k)

/-- [gauss::width::level_bits]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.level_bits_loop
  (num : Std.U128) (den : Std.U128) (step : Std.U128) (k : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun k1 => width.level_bits_loop.body num den step k1)
    k

/-- [gauss::width::level_bits]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.level_bits
  (num : Std.U128) (den : Std.U128) (step : Std.U128) : Result Std.U8 := do
  let k ← width.level_bits_loop num den step 0#usize
  let i ← lift (UScalar.cast .U8 k)
  4#u8 + i

/-- [gauss::width::make_ladder]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.make_ladder_loop.body
  (num : Std.U128) (den : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (m : Array Std.U8 12#usize) (power : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    12#usize) × Std.U128) (Array Std.U8 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some l =>
    let i ← power + 2#u128
    let i1 ← width.level_bits num den i
    let a ← Array.update m l i1
    let power1 ← power * 4#u128
    ok (cont (iter1, a, power1))

/-- [gauss::width::make_ladder]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.make_ladder_loop
  (iter : core.ops.range.Range Std.Usize) (num : Std.U128) (den : Std.U128)
  (m : Array Std.U8 12#usize) (power : Std.U128) :
  Result (Array Std.U8 12#usize)
  := do
  loop
    (fun (iter1, m1, power1) => width.make_ladder_loop.body num den iter1 m1
      power1)
    (iter, m, power)

/-- [gauss::width::make_ladder]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.make_ladder
  (num : Std.U128) (den : Std.U128) (j : Std.Usize) :
  Result (Array Std.U8 12#usize)
  := do
  let m := Array.repeat 12#usize 0#u8
  let m1 ←
    width.make_ladder_loop { start := 0#usize, «end» := j } num den m 1#u128
  let i ← Array.index_usize m1 0#usize
  let i1 ← i % 2#u8
  let i2 ← Array.index_usize m1 0#usize
  let i3 ← i2 + i1
  Array.update m1 0#usize i3

/-- [gauss::width::count_levels]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.count_levels_loop.body
  (num : Std.U128) (j : Std.Usize) (top : Std.U128) :
  Result (ControlFlow (Std.Usize × Std.U128) Std.Usize)
  := do
  if num > top
  then let top1 ← top * 4#u128
       let j1 ← j + 1#usize
       ok (cont (j1, top1))
  else ok (done j)

/-- [gauss::width::count_levels]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.count_levels_loop
  (num : Std.U128) (j : Std.Usize) (top : Std.U128) : Result Std.Usize := do
  loop
    (fun (j1, top1) => width.count_levels_loop.body num j1 top1)
    (j, top)

/-- [gauss::width::count_levels]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.count_levels
  (num : Std.U128) (den : Std.U128) : Result Std.Usize := do
  let top ← 496#u128 * den
  width.count_levels_loop num 0#usize top

/-- [gauss::width::ENTRY_BITS]
    Source: 'common/gauss/src/width.rs' -/
@[global_simps, irreducible] def _root_.gauss.width.ENTRY_BITS : Std.Usize := 104#usize

/-- [gauss::width::{gauss::width::Width}::new]: loop body 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop_body]
def _root_.gauss.width.Width.new_loop.body
  (entry : Array Std.U128 256#usize) (iter : core.ops.range.Range Std.Usize)
  (pattern : Array (Array Std.U8 64#usize) 104#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    64#usize) 104#usize)) (Array (Array Std.U8 64#usize) 104#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pattern)
  | some b =>
    let a ← width.row entry b
    let a1 ← Array.update pattern b a
    ok (cont (iter1, a1))

/-- [gauss::width::{gauss::width::Width}::new]: loop 0:
    Source: 'common/gauss/src/width.rs' -/
@[rust_loop]
def _root_.gauss.width.Width.new_loop
  (iter : core.ops.range.Range Std.Usize) (entry : Array Std.U128 256#usize)
  (pattern : Array (Array Std.U8 64#usize) 104#usize) :
  Result (Array (Array Std.U8 64#usize) 104#usize)
  := do
  loop
    (fun (iter1, pattern1) => width.Width.new_loop.body entry iter1 pattern1)
    (iter, pattern)

/-- [gauss::width::{gauss::width::Width}::new]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.Width.new (num : Std.U64) (den : Std.U64) : Result width.Width := do
  let n ← lift (core.convert.num.FromU128U64.from num)
  let d ← lift (core.convert.num.FromU128U64.from den)
  massert (0#u128 < d)
  let i ← 4#u128 * n
  massert (d <= i)
  let i1 ← 496#u128 <<< 24#i32
  let i2 ← i1 * d
  massert (n <= i2)
  let levels ← width.count_levels n d
  let ladder ← width.make_ladder n d levels
  let (bits, most) ← width.sums ladder
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) ladder
      { «end» := levels }
  let a ← weights.weights num den s
  let entry ← width.table a
  let a1 := Array.repeat 64#usize 0#u8
  let pattern := Array.repeat 104#usize a1
  let pattern1 ←
    width.Width.new_loop { start := 0#usize, «end» := width.ENTRY_BITS } entry
      pattern
  let i3 ← 1#u32 <<< 23#i32
  let i4 ← most / 2#u32
  let i5 ← i3 - i4
  ok { levels, ladder, bits, offset := i5, pattern := pattern1 }

/-- [gauss::width::alias_table]:
    Source: 'common/gauss/src/width.rs' -/
def _root_.gauss.width.alias_table
  (num : Std.U64) (den : Std.U64) : Result (Array Std.U128 256#usize) := do
  let n ← lift (core.convert.num.FromU128U64.from num)
  let d ← lift (core.convert.num.FromU128U64.from den)
  massert (0#u128 < d)
  let i ← 4#u128 * n
  massert (d <= i)
  let i1 ← 496#u128 <<< 24#i32
  let i2 ← i1 * d
  massert (n <= i2)
  let i3 ← width.count_levels n d
  let ladder ← width.make_ladder n d i3
  let i4 ← width.count_levels n d
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) ladder
      { «end» := i4 }
  let a ← weights.weights num den s
  width.table a

end gauss
