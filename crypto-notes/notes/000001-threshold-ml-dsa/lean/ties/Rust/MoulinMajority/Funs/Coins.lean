-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Relations
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::coins::COIN_BITS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.coins.COIN_BITS : Std.Usize := 764#usize

/-- [moulin_majority::coins::NOISE]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.coins.NOISE : Result Std.Usize :=
  moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS

/-- [moulin_majority::coins::MASKS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.coins.MASKS : Result Std.Usize := do
  let i ← coins.NOISE
  i + moulin_core.dist.NOISE_BITS

/-- [moulin_majority::coins::PAIRS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.coins.PAIRS : Std.Usize := 320#usize

/-- [moulin_majority::coins::MASK_PAIRS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.coins.MASK_PAIRS : Result Std.Usize := do
  let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
  i / 2#usize

/-- [moulin_majority::coins::TESTS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.coins.TESTS : Std.Usize := 15#usize

/-- [moulin_majority::coins::TIED]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.coins.TIED : Result Std.Usize := 1#usize + moulin_core.dist.CELLS

/-- [moulin_majority::coins::STEPS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.coins.STEPS : Array Std.Usize 6#usize :=
  Array.make 6#usize [
    320#usize, 352#usize, 373#usize, 75#usize, 30#usize, 15#usize
    ]

/-- [moulin_majority::coins::{impl core::default::Default for moulin_majority::coins::Work}::default]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Work.Insts.CoreDefaultDefault.default : Result coins.Work := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let r ← relations.Relations.Insts.CoreDefaultDefault.default
  ok
    { plain := s, next := (core.default.DefaultUsize.default), relations := r }

/-- Trait implementation: [moulin_majority::coins::{impl core::default::Default for moulin_majority::coins::Work}]
    Source: 'moulin/majority/src/coins.rs' -/
@[reducible]
def _root_.moulin_majority.coins.Work.Insts.CoreDefaultDefault : core.default.Default coins.Work := {
  default := coins.Work.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::coins::{moulin_majority::coins::Work}::masked]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Work.masked
  (self : coins.Work) (v : moulin_core.field.Fp) : Result coins.Work := do
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.plain
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 self.next
  let r ← relations.Relations.close self.relations v f
  let i ← self.next + 1#usize
  ok { self with next := i, relations := r }

/-- [moulin_majority::coins::{moulin_majority::coins::Work}::times]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Work.times
  (self : coins.Work) (x : moulin_core.field.Fp) (y : moulin_core.field.Fp) :
  Result coins.Work
  := do
  let r ← relations.Relations.product self.relations x y
  coins.Work.masked { self with relations := r } moulin_core.field.Fp.ZERO

/-- [moulin_majority::coins::{moulin_majority::coins::Work}::pairs]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Work.pairs_loop.body
  (bits : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (self : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let f ← Slice.index_usize bits i2
    let i3 ← 2#usize * i
    let f1 ← Slice.index_usize bits i3
    let self1 ← coins.Work.times self f f1
    ok (cont (iter1, self1))

/-- [moulin_majority::coins::{moulin_majority::coins::Work}::pairs]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Work.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (self : coins.Work)
  (bits : Slice moulin_core.field.Fp) :
  Result coins.Work
  := do
  loop
    (fun (iter1, self1) => coins.Work.pairs_loop.body bits iter1 self1)
    (iter, self)

/-- [moulin_majority::coins::{moulin_majority::coins::Work}::pairs]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Work.pairs
  (self : coins.Work) (bits : Slice moulin_core.field.Fp) :
  Result coins.Work
  := do
  let i := Slice.len bits
  let i1 ← i / 2#usize
  coins.Work.pairs_loop { start := 0#usize, «end» := i1 } self bits

/-- [moulin_majority::coins::number]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.number_loop.body
  (bits : Slice moulin_core.field.Fp) (period : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let f ← Slice.index_usize bits j
    let i ← j % period
    let i1 ← 1#i64 <<< i
    let f1 ← moulin_core.field.Fp.from_i64 i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [moulin_majority::coins::number]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.number_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice moulin_core.field.Fp)
  (period : Std.Usize) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => coins.number_loop.body bits period iter1 sum1)
    (iter, sum)

/-- [moulin_majority::coins::number]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.number
  (bits : Slice moulin_core.field.Fp) (period : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i := Slice.len bits
  coins.number_loop { start := 0#usize, «end» := i } bits period
    moulin_core.field.Fp.ZERO

/-- [moulin_majority::coins::on_digit]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.on_digit
  (f : Array Std.I64 4#usize) (low : moulin_core.field.Fp)
  (high : moulin_core.field.Fp) (pair : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  let i ← Array.index_usize f 1#usize
  let i1 ← Array.index_usize f 0#usize
  let i2 ← i - i1
  let a ← moulin_core.field.Fp.from_i64 i2
  let i3 ← Array.index_usize f 2#usize
  let i4 ← Array.index_usize f 0#usize
  let i5 ← i3 - i4
  let b ← moulin_core.field.Fp.from_i64 i5
  let i6 ← Array.index_usize f 0#usize
  let i7 ← Array.index_usize f 1#usize
  let i8 ← i6 - i7
  let i9 ← Array.index_usize f 2#usize
  let i10 ← i8 - i9
  let i11 ← Array.index_usize f 3#usize
  let i12 ← i10 + i11
  let c ← moulin_core.field.Fp.from_i64 i12
  let i13 ← Array.index_usize f 0#usize
  let f1 ← moulin_core.field.Fp.from_i64 i13
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul a low
  let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f2
  let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul b high
  let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
  let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul c pair
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f5 f6

/-- [moulin_majority::coins::DIGITS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.coins.DIGITS : Std.Usize := 23#usize

/-- [moulin_majority::coins::{impl core::default::Default for moulin_majority::coins::Comparisons}::default]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Comparisons.Insts.CoreDefaultDefault.default
  : Result coins.Comparisons := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s1 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.Usize
  ok { less := s, equal := s1, lengths := v }

/-- Trait implementation: [moulin_majority::coins::{impl core::default::Default for moulin_majority::coins::Comparisons}]
    Source: 'moulin/majority/src/coins.rs' -/
@[reducible]
def _root_.moulin_majority.coins.Comparisons.Insts.CoreDefaultDefault : core.default.Default
  coins.Comparisons := {
  default := coins.Comparisons.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::push]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Comparisons.push_loop.body
  (bits : Slice moulin_core.field.Fp) (pairs1 : Slice moulin_core.field.Fp)
  (k : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : coins.Comparisons) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Comparisons)
    coins.Comparisons)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some n =>
    let i := Slice.len pairs1
    let i1 ← i - 1#usize
    let i2 := Slice.len pairs1
    let i3 ← i2 - 1#usize
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n i3
    let i5 ← i1 - i4
    let i6 ← 2#usize * i5
    let i7 ← k >>> i6
    let i8 ← lift (i7 &&& 3#u64)
    let d ← lift (UScalar.hcast .I64 i8)
    let i9 ← 2#usize * i5
    let low ← Slice.index_usize bits i9
    let i10 ← 2#usize * i5
    let i11 ← i10 + 1#usize
    let high ← Slice.index_usize bits i11
    let i12 ← lift (IScalar.cast_fromBool .I64 (0#i64 < d))
    let i13 ← lift (IScalar.cast_fromBool .I64 (1#i64 < d))
    let i14 ← lift (IScalar.cast_fromBool .I64 (2#i64 < d))
    let f ← Slice.index_usize pairs1 i5
    let f1 ←
      coins.on_digit (Array.make 4#usize [ i12, i13, i14, 0#i64 ]) low high f
    let s ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.less f1
    let i15 ← lift (IScalar.cast_fromBool .I64 (d = 0#i64))
    let i16 ← lift (IScalar.cast_fromBool .I64 (d = 1#i64))
    let i17 ← lift (IScalar.cast_fromBool .I64 (d = 2#i64))
    let i18 ← lift (IScalar.cast_fromBool .I64 (d = 3#i64))
    let f2 ← Slice.index_usize pairs1 i5
    let f3 ←
      coins.on_digit (Array.make 4#usize [ i15, i16, i17, i18 ]) low high f2
    let s1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.equal f3
    ok (cont (iter1, { self with less := s, equal := s1 }))

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::push]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Comparisons.push_loop
  (iter : core.ops.range.Range Std.Usize) (self : coins.Comparisons)
  (bits : Slice moulin_core.field.Fp) (pairs1 : Slice moulin_core.field.Fp)
  (k : Std.U64) :
  Result coins.Comparisons
  := do
  loop
    (fun (iter1, self1) => coins.Comparisons.push_loop.body bits pairs1 k iter1
      self1)
    (iter, self)

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::push]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Comparisons.push
  (self : coins.Comparisons) (bits : Slice moulin_core.field.Fp)
  (pairs1 : Slice moulin_core.field.Fp) (k : Std.U64) :
  Result coins.Comparisons
  := do
  let self1 ←
    coins.Comparisons.push_loop { start := 0#usize, «end» := coins.DIGITS }
      self bits pairs1 k
  let i := Slice.len pairs1
  let v ← alloc.vec.Vec.push self1.lengths i
  ok { self1 with lengths := v }

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::open]: loop body 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Comparisons.open_loop0_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (work : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done work)
  | some j =>
    let i ← coins.DIGITS * c
    let i1 ← 2#usize * j
    let «at» ← i + i1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 «at»
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← «at» + 1#usize
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i2
    let work1 ← coins.Work.times work f f1
    let i3 ← 2#usize * j
    let i4 ← i3 + 2#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    if i4 != i5
    then
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v3 «at»
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
      let i6 ← «at» + 1#usize
      let f3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v4 i6
      let work2 ← coins.Work.times work1 f2 f3
      ok (cont (iter1, work2))
    else ok (cont (iter1, work1))

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::open]: loop 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Comparisons.open_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec Std.Usize) (work : coins.Work) (c : Std.Usize) :
  Result coins.Work
  := do
  loop
    (fun (iter1, work1) => coins.Comparisons.open_loop0_loop0.body s s1 v c
      iter1 work1)
    (iter, work)

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::open]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Comparisons.open_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (work : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done work)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    let i1 ← i / 2#usize
    let work1 ←
      coins.Comparisons.open_loop0_loop0 { start := 0#usize, «end» := i1 } s s1
        v work c
    ok (cont (iter1, work1))

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::open]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Comparisons.open_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec Std.Usize) (work : coins.Work) :
  Result coins.Work
  := do
  loop
    (fun (iter1, work1) => coins.Comparisons.open_loop0.body s s1 v iter1
      work1)
    (iter, work)

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::open]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Comparisons.open
  (self : coins.Comparisons) (work : coins.Work) : Result coins.Work := do
  let i := alloc.vec.Vec.len self.lengths
  coins.Comparisons.open_loop0 { start := 0#usize, «end» := i } self.less
    self.equal self.lengths work

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::join]: loop body 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Comparisons.join_loop0_loop0.body
  (products : Slice moulin_core.field.Fp) (n : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.Usize) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, s1, next))
  | some j =>
    let i ← 2#usize * j
    let i1 ← i + 2#usize
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← 2#usize * j
    let i3 ← «at» + i2
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i3
    let f1 ← Slice.index_usize products next
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i4 ← «at» + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i4
    let (s2, last, f3) ←
      if i1 = n
      then
        let v2 := index_mut_back f2
        let s3 := deref_mut_back v2
        ok (s3, true, moulin_core.field.Fp.ZERO)
      else
        do
        let i5 ← next + 1#usize
        let f4 ← Slice.index_usize products i5
        let v2 := index_mut_back f2
        let s3 := deref_mut_back v2
        ok (s3, false, f4)
    let (v2, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i5 ← «at» + j
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i5
    let (s3, i6) ←
      if last
      then
        let v3 := index_mut_back1 f3
        let s4 := deref_mut_back1 v3
        ok (s4, 1#usize)
      else
        let v3 := index_mut_back1 f3
        let s4 := deref_mut_back1 v3
        ok (s4, 2#usize)
    let next1 ← next + i6
    ok (cont (iter1, s2, s3, next1))

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::join]: loop 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Comparisons.join_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (products : Slice moulin_core.field.Fp) (next : Std.Usize) (n : Std.Usize)
  («at» : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, s2, s3, next1) => coins.Comparisons.join_loop0_loop0.body
      products n «at» iter1 s2 s3 next1)
    (iter, s, s1, next)

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::join]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Comparisons.join_loop0.body
  (products : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize) ((moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec Std.Usize) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, s1, v, next))
  | some c =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    let «at» ← coins.DIGITS * c
    let i ← n / 2#usize
    let (s2, s3, next1) ←
      coins.Comparisons.join_loop0_loop0 { start := 0#usize, «end» := i } s s1
        products next n «at»
    let i1 ← n % 2#usize
    let (s4, s5) ←
      if i1 = 1#usize
      then
        do
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
        let i2 ← «at» + n
        let i3 ← i2 - 1#usize
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v1 i3
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
        let i4 ← «at» + n
        let i5 ← i4 - 1#usize
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v2 i5
        let (v3, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
        let i6 ← n / 2#usize
        let i7 ← «at» + i6
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v3 i7
        let (v4, deref_mut_back1) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
        let i8 ← n / 2#usize
        let i9 ← «at» + i8
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v4 i9
        let v5 := index_mut_back1 f1
        let s6 := deref_mut_back1 v5
        let v6 := index_mut_back f
        let s7 := deref_mut_back v6
        ok (s7, s6)
      else ok (s2, s3)
    let i2 ← n / 2#usize
    let left ← n - i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v c
    let v1 := index_mut_back left
    ok (cont (iter1, s4, s5, v1, next1))

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::join]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Comparisons.join_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec Std.Usize) (products : Slice moulin_core.field.Fp)
  (next : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, s2, s3, v1, next1) => coins.Comparisons.join_loop0.body
      products iter1 s2 s3 v1 next1)
    (iter, s, s1, v, next)

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::join]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Comparisons.join
  (self : coins.Comparisons) (products : Slice moulin_core.field.Fp) :
  Result (Std.Usize × coins.Comparisons)
  := do
  let i := alloc.vec.Vec.len self.lengths
  let (s, s1, v, next) ←
    coins.Comparisons.join_loop0 { start := 0#usize, «end» := i } self.less
      self.equal self.lengths products 0#usize
  ok (next, { less := s, equal := s1, lengths := v })

/-- [moulin_majority::coins::{moulin_majority::coins::Comparisons}::segment]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Comparisons.segment
  (self : coins.Comparisons) (c : Std.Usize) (j : Std.Usize) :
  Result (Array moulin_core.field.Fp 2#usize)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.less
  let i ← coins.DIGITS * c
  let i1 ← i + j
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v i1
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.equal
  let i2 ← coins.DIGITS * c
  let i3 ← i2 + j
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 i3
  ok (Array.make 2#usize [ f, f1 ])

/-- [moulin_majority::coins::SETS]
    Source: 'moulin/majority/src/coins.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.coins.SETS : Result Std.Usize := do
  let i ← moulin_core.dist.TOP_BITS
  1#usize <<< i

/-- [moulin_majority::coins::one_hot]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.one_hot_loop.body
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some n =>
    let i ← coins.SETS
    let i1 ← n / i
    let bit ← 1#usize <<< i1
    let i2 ← coins.SETS
    let set ← n % i2
    let i3 ← lift (set &&& bit)
    if i3 = 0#usize
    then
      let f ← Slice.index_usize values set
      let i4 ← lift (set ||| bit)
      let f1 ← Slice.index_usize values i4
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let s ← Slice.update values set f2
      ok (cont (iter1, s))
    else ok (cont (iter1, values))

/-- [moulin_majority::coins::one_hot]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.one_hot_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => coins.one_hot_loop.body iter1 values1)
    (iter, values)

/-- [moulin_majority::coins::one_hot]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.one_hot
  (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← moulin_core.dist.TOP_BITS
  let i1 ← coins.SETS
  let i2 ← i * i1
  coins.one_hot_loop { start := 0#usize, «end» := i2 } values

/-- [moulin_majority::coins::subsets]: loop body 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.subsets_loop0_loop0.body
  (b : Std.Usize) (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i ← lift (y &&& b)
    if i = y
    then
      let out1 ←
        alloc.vec.Vec.push out (Array.make 2#usize [ x, y ] : Array Std.Usize
          2#usize)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority::coins::subsets]: loop 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.subsets_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (x : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => coins.subsets_loop0_loop0.body b x iter1 out1)
    (iter, out)

/-- [moulin_majority::coins::subsets]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.subsets_loop0.body
  (a : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (x &&& a)
    let i1 ← if i = x
             then b + 1#usize
             else ok 1#usize
    let out1 ←
      coins.subsets_loop0_loop0 { start := 1#usize, «end» := i1 } b out x
    ok (cont (iter1, out1))

/-- [moulin_majority::coins::subsets]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.subsets_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => coins.subsets_loop0.body a b iter1 out1)
    (iter, out)

/-- [moulin_majority::coins::subsets]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.subsets
  (a : Std.Usize) (b : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let i ← a + 1#usize
  coins.subsets_loop0 { start := 1#usize, «end» := i } a b out

/-- [moulin_majority::coins::joins]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.joins
  (step : Std.Usize) : Result (alloc.vec.Vec (Array Std.Usize 2#usize)) := do
  if step = 1#usize
  then
    let out ←
      coins.subsets 96#usize 24#usize (alloc.vec.Vec.new (Array Std.Usize
        2#usize))
    coins.subsets 6#usize 1#usize out
  else
    if step = 2#usize
    then
      coins.subsets 120#usize 7#usize (alloc.vec.Vec.new (Array Std.Usize
        2#usize))
    else ok (alloc.vec.Vec.new (Array Std.Usize 2#usize))

/-- [moulin_majority::coins::{impl core::default::Default for moulin_majority::coins::Coins}::default]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.Insts.CoreDefaultDefault.default : Result coins.Coins := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let a ← core.default.DefaultArray.default 13#usize core.default.DefaultU64
  let c ← coins.Comparisons.Insts.CoreDefaultDefault.default
  let s1 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  ok { bits := s, bounds := a, tests := c, sets := s1 }

/-- Trait implementation: [moulin_majority::coins::{impl core::default::Default for moulin_majority::coins::Coins}]
    Source: 'moulin/majority/src/coins.rs' -/
@[reducible]
def _root_.moulin_majority.coins.Coins.Insts.CoreDefaultDefault : core.default.Default coins.Coins
  := {
  default := coins.Coins.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::under]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.under
  (bits : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (bounds : Array Std.U64 13#usize) :
  Result coins.Coins
  := do
  let c ← coins.Comparisons.Insts.CoreDefaultDefault.default
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  ok { bits, bounds, tests := c, sets := s }

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::new]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (bounds : Array Std.U64 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    13#usize)) (Array Std.U64 13#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bounds)
  | some u =>
    let (_, i, _) ← Array.index_usize moulin_core.dist.THRESHOLDS u
    let a ← Array.update bounds u i
    ok (cont (iter1, a))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::new]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.new_loop
  (iter : core.ops.range.Range Std.Usize) (bounds : Array Std.U64 13#usize) :
  Result (Array Std.U64 13#usize)
  := do
  loop
    (fun (iter1, bounds1) => coins.Coins.new_loop.body iter1 bounds1)
    (iter, bounds)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::new]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.new
  (bits : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result coins.Coins
  := do
  let bounds := Array.repeat 13#usize 0#u64
  let s ← lift (Array.to_slice bounds)
  let i := Slice.len s
  let bounds1 ← coins.Coins.new_loop { start := 0#usize, «end» := i } bounds
  coins.Coins.under bits bounds1

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::candidate]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.candidate
  (self : coins.Coins) (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← k / 2#usize
  let i1 ← coins.COIN_BITS * i
  let i2 ← coins.MASKS
  let i3 ← i1 + i2
  let i4 ← k % 2#usize
  let i5 ← moulin_core.dist.CANDIDATE_BITS * i4
  let «at» ← i3 + i5
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
  let i6 ← «at» + moulin_core.dist.CANDIDATE_BITS
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fp) v { start := «at», «end» := i6 }

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.open_loop0.body
  (self : coins.Coins) (iter : core.ops.range.Range Std.Usize)
  (work : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    (coins.Coins × coins.Work))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, work))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
    let i1 ← coins.COIN_BITS * i
    let i2 ← coins.COIN_BITS * i
    let i3 ← coins.NOISE
    let i4 ← i2 + i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i1, «end» := i4 }
    let work1 ← coins.Work.pairs work s
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
    let i5 ← coins.COIN_BITS * i
    let i6 ← coins.MASKS
    let i7 ← i5 + i6
    let i8 ← i + 1#usize
    let i9 ← coins.COIN_BITS * i8
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v1 { start := i7, «end» := i9 }
    let work2 ← coins.Work.pairs work1 s1
    ok (cont (iter1, work2))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.open_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins)
  (work : coins.Work) :
  Result (coins.Coins × coins.Work)
  := do
  loop
    (fun (iter1, work1) => coins.Coins.open_loop0.body self iter1 work1)
    (iter, work)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]: loop body 2:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.open_loop1_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (joins : alloc.vec.Vec (Array Std.Usize 2#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (work : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done work)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← coins.SETS
    let i1 ← i * k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) joins j
    let i2 ← Array.index_usize a 0#usize
    let i3 ← i1 + i2
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i3
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i4 ← coins.SETS
    let i5 ← i4 * k
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) joins j
    let i6 ← Array.index_usize a1 1#usize
    let i7 ← i5 + i6
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i7
    let work1 ← coins.Work.times work f f1
    ok (cont (iter1, work1))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]: loop 2:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.open_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (work : coins.Work) (joins : alloc.vec.Vec (Array Std.Usize 2#usize))
  (k : Std.Usize) :
  Result coins.Work
  := do
  loop
    (fun (iter1, work1) => coins.Coins.open_loop1_loop0.body s joins k iter1
      work1)
    (iter, work)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]: loop body 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.open_loop1.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (joins : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (work : coins.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Work)
    coins.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done work)
  | some k =>
    let i := alloc.vec.Vec.len joins
    let work1 ←
      coins.Coins.open_loop1_loop0 { start := 0#usize, «end» := i } s work
        joins k
    ok (cont (iter1, work1))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]: loop 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.open_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (work : coins.Work) (joins : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result coins.Work
  := do
  loop
    (fun (iter1, work1) => coins.Coins.open_loop1.body s joins iter1 work1)
    (iter, work)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::open]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.open
  (self : coins.Coins) (step : Std.Usize) (work : coins.Work) :
  Result coins.Work
  := do
  let (self1, i) ←
    if step = 0#usize
    then
      do
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
      let i1 := alloc.vec.Vec.len v
      let i2 ← i1 / coins.COIN_BITS
      ok (self, i2)
    else ok (self, 0#usize)
  let (self2, work1) ←
    coins.Coins.open_loop0 { start := 0#usize, «end» := i } self1 work
  let work2 ← coins.Comparisons.open self2.tests work1
  let joins ← coins.joins step
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self2.sets
  let i1 := alloc.vec.Vec.len v
  let i2 ← coins.SETS
  let i3 ← i1 / i2
  coins.Coins.open_loop1 { start := 0#usize, «end» := i3 } self2.sets work2
    joins

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.start_loop0.body
  (i : Std.Usize) (pairs1 : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Coins)
    coins.Coins)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some u =>
    let (n, _, _) ← Array.index_usize moulin_core.dist.THRESHOLDS u
    let bound ← Array.index_usize self.bounds u
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
    let i1 ← coins.COIN_BITS * i
    let i2 ← moulin_core.dist.NUMBER_BITS * n
    let i3 ← i1 + i2
    let i4 ← coins.COIN_BITS * i
    let i5 ← n + 1#usize
    let i6 ← moulin_core.dist.NUMBER_BITS * i5
    let i7 ← i4 + i6
    let bits ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i3, «end» := i7 }
    let i8 ← coins.DIGITS * n
    let i9 ← n + 1#usize
    let i10 ← coins.DIGITS * i9
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) pairs1 { start := i8, «end» := i10 }
    let c ← coins.Comparisons.push self.tests bits s bound
    ok (cont (iter1, { self with tests := c }))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.start_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins) (i : Std.Usize)
  (pairs1 : Slice moulin_core.field.Fp) :
  Result coins.Coins
  := do
  loop
    (fun (iter1, self1) => coins.Coins.start_loop0.body i pairs1 iter1 self1)
    (iter, self)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]: loop body 2:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.start_loop1_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sets : moulin_core.secret.Secret (Array moulin_core.field.Fp 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 128#usize)))
    (moulin_core.secret.Secret (Array moulin_core.field.Fp 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some bit =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← lift (UScalar.cast .Usize moulin_core.dist.CELL_LOG)
    let i1 ← «at» + i
    let i2 ← i1 + bit
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let (a, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sets
    let i3 ← 1#usize <<< bit
    let a1 ← Array.update a i3 f
    let s1 := deref_mut_back a1
    ok (cont (iter1, s1))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]: loop 2:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.start_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize)
  (sets : moulin_core.secret.Secret (Array moulin_core.field.Fp 128#usize)) :
  Result (moulin_core.secret.Secret (Array moulin_core.field.Fp 128#usize))
  := do
  loop
    (fun (iter1, sets1) => coins.Coins.start_loop1_loop0.body s «at» iter1
      sets1)
    (iter, sets)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]: loop body 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.start_loop1.body
  (i : Std.Usize) (pairs1 : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Coins)
    coins.Coins)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i1 ← coins.COIN_BITS * i
    let i2 ← coins.MASKS
    let i3 ← i1 + i2
    let i4 ← moulin_core.dist.CANDIDATE_BITS * c
    let «at» ← i3 + i4
    let i5 ← 22#usize * c
    let i6 ← coins.MASK_PAIRS
    let i7 ← i6 + i5
    let i8 ← c + 1#usize
    let i9 ← 22#usize * i8
    let i10 ← coins.MASK_PAIRS
    let i11 ← i10 + i9
    let pairs2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) pairs1 { start := i7, «end» := i11 }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
    let i12 ← «at» + moulin_core.dist.CANDIDATE_BITS
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := «at», «end» := i12 }
    let i13 ← moulin_core.field.P
    let c1 ← coins.Comparisons.push self.tests s pairs2 i13
    let a := Array.repeat 128#usize moulin_core.field.Fp.ZERO
    let sets ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
        128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) a
    let i14 ← moulin_core.dist.TOP_BITS
    let sets1 ←
      coins.Coins.start_loop1_loop0 { start := 0#usize, «end» := i14 }
        self.bits «at» sets
    let f ← Slice.index_usize pairs2 19#usize
    let f1 ← Slice.index_usize pairs2 20#usize
    let f2 ← Slice.index_usize pairs2 21#usize
    let (a1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sets1
    let a2 ← Array.update a1 0#usize moulin_core.field.Fp.ONE
    let sets2 := deref_mut_back a2
    let (a3, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sets2
    let a4 ← Array.update a3 6#usize f
    let sets3 := deref_mut_back1 a4
    let (a5, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sets3
    let a6 ← Array.update a5 24#usize f1
    let sets4 := deref_mut_back2 a6
    let (a7, deref_mut_back3) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sets4
    let a8 ← Array.update a7 96#usize f2
    let sets5 := deref_mut_back3 a8
    let a9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 128#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) sets5
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice moulin_core.field.Fp)) a9 ()
    let s2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes self.sets s1
    ok (cont (iter1, { self with tests := c1, sets := s2 }))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]: loop 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.start_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins) (i : Std.Usize)
  (pairs1 : Slice moulin_core.field.Fp) :
  Result coins.Coins
  := do
  loop
    (fun (iter1, self1) => coins.Coins.start_loop1.body i pairs1 iter1 self1)
    (iter, self)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::start]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.start
  (self : coins.Coins) (i : Std.Usize) (pairs1 : Slice moulin_core.field.Fp) :
  Result coins.Coins
  := do
  let s ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
  let i1 := Slice.len s
  let self1 ←
    coins.Coins.start_loop0 { start := 0#usize, «end» := i1 } self i pairs1
  coins.Coins.start_loop1 { start := 0#usize, «end» := 2#usize } self1 i pairs1

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::land]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.land_loop0.body
  (products : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coins.Coins)
    coins.Coins)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← coins.PAIRS * i
    let i2 ← i + 1#usize
    let i3 ← coins.PAIRS * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) products { start := i1, «end» := i3 }
    let self1 ← coins.Coins.start self i s
    ok (cont (iter1, self1))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::land]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.land_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coins.Coins)
  (products : Slice moulin_core.field.Fp) :
  Result coins.Coins
  := do
  loop
    (fun (iter1, self1) => coins.Coins.land_loop0.body products iter1 self1)
    (iter, self)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::land]: loop body 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.land_loop1.body
  (products : Slice moulin_core.field.Fp) (first : Std.Usize)
  (joins : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some n =>
    let i := alloc.vec.Vec.len joins
    let k ← n / i
    let i1 := alloc.vec.Vec.len joins
    let i2 ← n % i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) joins i2
    let x ← Array.index_usize a 0#usize
    let y ← Array.index_usize a 1#usize
    let i3 ← first + n
    let f ← Slice.index_usize products i3
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i4 ← coins.SETS
    let i5 ← i4 * k
    let i6 ← lift (x ||| y)
    let i7 ← i5 + i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i7
    let v1 := index_mut_back f
    let s1 := deref_mut_back v1
    ok (cont (iter1, s1))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::land]: loop 1:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.land_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (products : Slice moulin_core.field.Fp) (first : Std.Usize)
  (joins : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1) => coins.Coins.land_loop1.body products first joins iter1
      s1)
    (iter, s)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::land]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.land
  (self : coins.Coins) (step : Std.Usize)
  (products : Slice moulin_core.field.Fp) :
  Result coins.Coins
  := do
  let i ←
    if step = 0#usize
    then let i1 := Slice.len products
         i1 / coins.PAIRS
    else ok 0#usize
  let self1 ←
    coins.Coins.land_loop0 { start := 0#usize, «end» := i } self products
  if step > 0#usize
  then
    let (first, c) ← coins.Comparisons.join self1.tests products
    let joins ← coins.joins step
    let i1 := Slice.len products
    let i2 ← i1 - first
    let s ←
      coins.Coins.land_loop1 { start := 0#usize, «end» := i2 } self1.sets
        products first joins
    ok { self1 with tests := c, sets := s }
  else ok self1

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::in_range]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.in_range
  (self : coins.Coins) (k : Std.Usize) : Result moulin_core.field.Fp := do
  let i ← k / 2#usize
  let i1 ← coins.TESTS * i
  let s ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
  let i2 := Slice.len s
  let i3 ← i1 + i2
  let i4 ← k % 2#usize
  let i5 ← i3 + i4
  let a ← coins.Comparisons.segment self.tests i5 0#usize
  Array.index_usize a 0#usize

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::tied]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.Coins.tied_loop.body
  (c : coins.Comparisons) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let (_, _, i) ← Array.index_usize moulin_core.dist.THRESHOLDS u
    let i1 ← 1#i64 <<< i
    let f ← moulin_core.field.Fp.from_i64 i1
    let i2 ← k / 2#usize
    let i3 ← coins.TESTS * i2
    let i4 ← i3 + u
    let a ← coins.Comparisons.segment c i4 0#usize
    let f1 ← Array.index_usize a 0#usize
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::tied]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.Coins.tied_loop
  (iter : core.ops.range.Range Std.Usize) (c : coins.Comparisons)
  (k : Std.Usize) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => coins.Coins.tied_loop.body c k iter1 sum1)
    (iter, sum)

/-- [moulin_majority::coins::{moulin_majority::coins::Coins}::tied]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.Coins.tied
  (self : coins.Coins) (k : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← k / 2#usize
  let «at» ← coins.COIN_BITS * i
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
  let i1 ← coins.NOISE
  let i2 ← «at» + i1
  let i3 ← coins.MASKS
  let i4 ← «at» + i3
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v { start := i2, «end» := i4 }
  let f ← coins.number s moulin_core.dist.NOISE_PERIOD
  let s1 ← coins.Coins.candidate self k
  let f1 ← coins.number s1 moulin_core.dist.CANDIDATE_BITS
  let sum ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let s2 ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
  let i5 := Slice.len s2
  let sum1 ←
    coins.Coins.tied_loop { start := 0#usize, «end» := i5 } self.tests k sum
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.sets
  let i6 ← coins.SETS
  let i7 ← i6 * k
  let i8 ← k + 1#usize
  let i9 ← coins.SETS
  let i10 ← i9 * i8
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v1 { start := i7, «end» := i10 }
  let v2 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s3
  let hot ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) hot
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s5 ← coins.one_hot s4
  let out1 ←
    moulin_core.secret.SecretVec.push
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out sum1
  let v4 := deref_mut_back1 s5
  let hot1 := deref_mut_back v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) hot1
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v5 { «end» := moulin_core.dist.CELLS }
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out1 s6

/-- [moulin_majority::coins::first_one]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.first_one_loop.body
  (bits : Slice moulin_core.field.Fp) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some back =>
    let i ← b - 1#usize
    let i1 ← i - back
    let f ← Slice.index_usize bits i1
    let b1 ←
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
        moulin_core.field.Fp.ONE
    if b1
    then let i2 ← b - 1#usize
         let first1 ← i2 - back
         ok (cont (iter1, first1))
    else ok (cont (iter1, first))

/-- [moulin_majority::coins::first_one]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.first_one_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice moulin_core.field.Fp)
  (b : Std.Usize) (first : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, first1) => coins.first_one_loop.body bits b iter1 first1)
    (iter, first)

/-- [moulin_majority::coins::first_one]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.first_one
  (bits : Slice moulin_core.field.Fp) (a : Std.Usize) (b : Std.Usize) :
  Result Std.Usize
  := do
  let i ← b - a
  coins.first_one_loop { start := 0#usize, «end» := i } bits b b

/-- [moulin_majority::coins::are_bits]: loop body 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coins.are_bits_loop.body
  (values : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (bits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    if bits
    then
      let f ← Slice.index_usize values i
      let b ←
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
          moulin_core.field.Fp.ZERO
      if b
      then ok (cont (iter1, true))
      else
        let f1 ← Slice.index_usize values i
        let bits1 ←
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1
            moulin_core.field.Fp.ONE
        ok (cont (iter1, bits1))
    else ok (cont (iter1, false))

/-- [moulin_majority::coins::are_bits]: loop 0:
    Source: 'moulin/majority/src/coins.rs' -/
@[rust_loop]
def _root_.moulin_majority.coins.are_bits_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (bits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, bits1) => coins.are_bits_loop.body values iter1 bits1)
    (iter, bits)

/-- [moulin_majority::coins::are_bits]:
    Source: 'moulin/majority/src/coins.rs' -/
def _root_.moulin_majority.coins.are_bits (values : Slice moulin_core.field.Fp) : Result Bool := do
  let i := Slice.len values
  coins.are_bits_loop { start := 0#usize, «end» := i } values true

end moulin_majority
