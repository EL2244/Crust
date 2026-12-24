-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Fixed
import Rust.Ogive.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::round::{ogive::round::Grid}::point]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.Grid.point
  (self : round.Grid) (k : Std.I32) : Result (Std.I32 × Std.U32) := do
  let n ← lift (UScalar.hcast .I32 self.points)
  let under ← k >>> 31#i32
  let i ← n - 1#i32
  let i1 ← lift (core.num.I32.wrapping_sub i k)
  let «over» ← i1 >>> 31#i32
  let i2 ← lift (UScalar.hcast .I32 self.step)
  let i3 ← lift (core.num.I32.wrapping_mul k i2)
  let i4 ← lift (core.num.I32.wrapping_add i3 under)
  let «at» ← lift (core.num.I32.wrapping_sub i4 «over»)
  let i5 ← lift (under &&& n)
  let i6 ← lift (core.num.I32.wrapping_add k i5)
  let i7 ← lift («over» &&& n)
  let i8 ← lift (core.num.I32.wrapping_sub i6 i7)
  let i9 ← lift (IScalar.hcast .U32 i8)
  ok («at», i9)

/-- [ogive::round::equal]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.equal (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (a ^^^ b)
  let i1 ← lift (core.num.U64.wrapping_sub i 1#u64)
  i1 >>> 63#i32

/-- [ogive::round::{ogive::round::Grid}::side]: loop body 0:
    Source: 'ogive/src/round.rs' -/
@[rust_loop_body]
def _root_.ogive.round.Grid.impl.side_loop.body
  (i : Std.U128) (cx : Std.U64) (i1 : Std.U128) (i2 : Std.U128)
  (coin : Std.U128) (iter : core.ops.range.Range Std.U64) (count : round.Count)
  (w : Std.U128) (a : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × round.Count × Std.U128
    × Std.U128) round.Count)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done count)
  | some i3 =>
    let i4 ← w >>> 15#i32
    let i5 ← lift (core.num.U128.wrapping_add count.sum i4)
    let i6 ← lift (core.num.U128.wrapping_sub coin i5)
    let i7 ← i6 >>> 127#i32
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← lift (i8 ^^^ 1#u64)
    let i10 ← lift (core.num.U64.wrapping_add count.passed i9)
    let w1 ← fixed.mul w a
    let i11 ← i3 + 1#u64
    let i12 ← round.equal cx i11
    let i13 ← fixed.mask i12
    let next ← fixed.choose i13 i2 i
    let i14 ← i3 + 2#u64
    let i15 ← round.equal cx i14
    let i16 ← fixed.mask i15
    let i17 ← fixed.choose i16 i1 next
    let a1 ← fixed.mul a i17
    ok (cont (iter1, { sum := i5, passed := i10 }, w1, a1))

/-- [ogive::round::{ogive::round::Grid}::side]: loop 0:
    Source: 'ogive/src/round.rs' -/
@[rust_loop]
def _root_.ogive.round.Grid.impl.side_loop
  (iter : core.ops.range.Range Std.U64) (i : Std.U128) (cx : Std.U64)
  (i1 : Std.U128) (i2 : Std.U128) (coin : Std.U128) (count : round.Count)
  (w : Std.U128) (a : Std.U128) :
  Result round.Count
  := do
  loop
    (fun (iter1, count1, w1, a1) => round.Grid.impl.side_loop.body i cx i1 i2
      coin iter1 count1 w1 a1)
    (iter, count, w, a)

/-- [ogive::round::{ogive::round::Grid}::side]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.Grid.impl.side
  (self : round.Grid) (w : Std.U128) (a : Std.U128) (cx : Std.U64)
  (gap : round.Gap) (coin : Std.U128) (count : round.Count) :
  Result round.Count
  := do
  let i ← round.equal cx 0#u64
  let first ← fixed.mask i
  let i1 ← round.equal cx 1#u64
  let second ← fixed.mask i1
  let i2 ← fixed.ONE
  let i3 ← fixed.choose first gap.down i2
  let w1 ← fixed.mul w i3
  let i4 ← fixed.ONE
  let i5 ← fixed.choose second gap.down i4
  let i6 ← fixed.choose first self.lam i5
  let a1 ← fixed.mul a i6
  round.Grid.impl.side_loop { start := 0#u64, «end» := self.side } self.gam cx
    gap.into gap.past coin count w1 a1

/-- [ogive::round::{ogive::round::Grid}::scale]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.Grid.scale (self : round.Grid) (x : Std.U64) : Result Std.U128 := do
  let i ← lift (core.convert.num.FromU128U64.from x)
  let i1 ← self.kap >>> 64#i32
  let high ← lift (core.num.U128.wrapping_mul i i1)
  let i2 ← lift (core.convert.num.FromU128U64.from x)
  let i3 ← lift (self.kap &&& 18446744073709551615#u128)
  let low ← lift (core.num.U128.wrapping_mul i2 i3)
  let i4 ← high <<< 36#i32
  let i5 ← low >>> 28#i32
  ok (core.num.U128.wrapping_add i4 i5)

/-- [ogive::round::size]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.size (x : Std.I64) : Result (Std.U64 × Std.U64) := do
  let sign ← x >>> 63#i32
  let i ← lift (x ^^^ sign)
  let i1 ← lift (core.num.I64.wrapping_sub i sign)
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← lift (sign &&& 1#i64)
  let i4 ← lift (IScalar.hcast .U64 i3)
  ok (i2, i4)

/-- [ogive::round::{ogive::round::Grid}::signed]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.Grid.signed
  (self : round.Grid) (x : Std.I64) : Result (Std.U128 × Std.U128) := do
  let (x1, negative) ← round.size x
  let i ← round.Grid.scale self x1
  let i1 ← i >>> 5#i32
  let (up, down) ← fixed.exp_both i1 4#u32 5#usize
  let i2 ← fixed.mask negative
  let i3 ← lift (up ^^^ down)
  let swap ← lift (i2 &&& i3)
  let i4 ← lift (up ^^^ swap)
  let i5 ← lift (down ^^^ swap)
  ok (i4, i5)

/-- [ogive::round::pick]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.pick
  (bit : Std.U64) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← fixed.mask bit
  let i1 ← lift (core.convert.num.FromU128U64.from a)
  let i2 ← lift (core.convert.num.FromU128U64.from b)
  let i3 ← fixed.choose i i1 i2
  ok (UScalar.cast .U64 i3)

/-- [ogive::round::below]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.below (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub a b)
  i >>> 63#i32

/-- [ogive::round::{ogive::round::Grid}::round]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.Grid.round
  (self : round.Grid) (centre : Std.U64) (coin : Std.U128) :
  Result (Std.I32 × Std.U64)
  := do
  let i ← lift (core.convert.num.FromU128U64.from centre)
  let i1 ← lift (core.num.U128.wrapping_mul i self.inverse)
  let i2 ← i1 >>> 70#i32
  let whole ← lift (UScalar.cast .U64 i2)
  let i3 ← round.equal whole self.points
  let k0 ← lift (core.num.U64.wrapping_sub whole i3)
  let i4 ← lift (core.num.U64.wrapping_mul k0 self.step)
  let s ← lift (core.num.U64.wrapping_sub centre i4)
  let i5 ← s <<< 1#i32
  let i6 ← lift (core.num.U64.wrapping_sub i5 self.step)
  let t ← lift (UScalar.hcast .I64 i6)
  let i7 ← lift (UScalar.hcast .I64 self.step)
  let i8 ← lift (core.num.I64.wrapping_mul t i7)
  let (p, m) ← round.Grid.signed self i8
  let i9 ← lift (core.num.I64.wrapping_mul t t)
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← round.Grid.scale self i10
  let i12 ← i11 >>> 6#i32
  let i13 ← fixed.exp_down i12 4#u32 4#usize
  let w ← fixed.mul self.c0 i13
  let i14 ← self.points - 1#u64
  let above ← lift (core.num.U64.wrapping_sub i14 k0)
  let under ← lift (core.num.U64.wrapping_add k0 1#u64)
  let up ← round.below above self.side
  let cu ← round.pick up above self.side
  let i15 ← round.below under self.side
  let cd ← round.pick i15 under self.side
  let i16 ← lift (core.num.U64.wrapping_sub self.step s)
  let i17 ← lift (core.num.U64.wrapping_mul cu self.step)
  let i18 ← lift (core.num.U64.wrapping_add i16 i17)
  let i19 ← lift (core.num.U64.wrapping_mul cd self.step)
  let i20 ← lift (core.num.U64.wrapping_add s i19)
  let y ← round.pick up i18 i20
  let i21 ← lift (core.num.U64.wrapping_mul y 2#u64)
  let i22 ← lift (core.num.U64.wrapping_add i21 1#u64)
  let i23 ← round.Grid.scale self i22
  let (tp, tm) ← fixed.exp_both i23 0#u32 3#usize
  let i24 ← fixed.mul self.gam tm
  let i25 ← fixed.mul self.gam_lam tp
  let i26 ← fixed.mul w m
  let i27 ← fixed.mul self.gam m
  let i28 ← fixed.mul i27 m
  let count ←
    round.Grid.impl.side self i26 i28 cd
      { down := tm, into := i24, past := i25 } coin
      { sum := 0#u128, passed := 0#u64 }
  let i29 ← fixed.mul w p
  let i30 ← fixed.mul self.gam p
  let i31 ← fixed.mul i30 p
  let count1 ←
    round.Grid.impl.side self i29 i31 cu
      { down := tm, into := i24, past := i25 } coin count
  let i32 ← round.below count1.passed self.side
  let i33 ← lift (core.num.U64.wrapping_sub k0 count1.passed)
  let i34 ← lift (core.num.U64.wrapping_add k0 1#u64)
  let i35 ← lift (core.num.U64.wrapping_add i34 count1.passed)
  let i36 ← lift (core.num.U64.wrapping_sub i35 self.side)
  let k ← round.pick i32 i33 i36
  let i37 ← lift (UScalar.hcast .I32 k)
  let i38 ← 2#u64 * self.side
  let i39 ← round.equal count1.passed i38
  ok (i37, i39)

/-- [ogive::round::reach]: loop body 0:
    Source: 'ogive/src/round.rs' -/
@[rust_loop_body]
def _root_.ogive.round.reach_loop.body
  (step : Std.U64) (v : Std.U64) (h : Std.U64) :
  Result (ControlFlow Std.U64 Std.U64)
  := do
  let i ← h * h
  let i1 ← i * step
  let i2 ← i1 * step
  let i3 ← 144#u64 * v
  if i2 < i3
  then let h1 ← h + 1#u64
       ok (cont h1)
  else ok (done h)

/-- [ogive::round::reach]: loop 0:
    Source: 'ogive/src/round.rs' -/
@[rust_loop]
def _root_.ogive.round.reach_loop
  (step : Std.U64) (v : Std.U64) (h : Std.U64) : Result Std.U64 := do
  loop
    (fun h1 => round.reach_loop.body step v h1)
    h

/-- [ogive::round::reach]:
    Source: 'ogive/src/round.rs' -/
@[reducible]
def _root_.ogive.round.reach (step : Std.U64) (v : Std.U64) : Result Std.U64 := do
  round.reach_loop step v 1#u64

/-- [ogive::round::HEIGHT]
    Source: 'ogive/src/round.rs' -/
@[global_simps, irreducible]
def _root_.ogive.round.HEIGHT : Array (Array Std.U64 2#usize) 4#usize :=
  Array.make 4#usize [
    Array.make 2#usize [ 133300000#u64, 10431884462742158593#u64 ],
    Array.make 2#usize [ 126800000#u64, 10695208508771563893#u64 ],
    Array.make 2#usize [ 222800000#u64, 11728001769879543431#u64 ],
    Array.make 2#usize [ 210000000#u64, 11079237579241571114#u64 ]
    ]

/-- [ogive::round::height]: loop body 0:
    Source: 'ogive/src/round.rs' -/
@[rust_loop_body]
def _root_.ogive.round.height_loop.body
  (v : Std.U64) (iter : core.ops.range.Range Std.Usize) (c : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some a =>
    let a1 ← Array.index_usize round.HEIGHT a
    let i ← Array.index_usize a1 0#usize
    if i = v
    then
      let a2 ← Array.index_usize round.HEIGHT a
      let c1 ← Array.index_usize a2 1#usize
      ok (cont (iter1, c1))
    else ok (cont (iter1, c))

/-- [ogive::round::height]: loop 0:
    Source: 'ogive/src/round.rs' -/
@[rust_loop]
def _root_.ogive.round.height_loop
  (iter : core.ops.range.Range Std.Usize) (v : Std.U64) (c : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, c1) => round.height_loop.body v iter1 c1)
    (iter, c)

/-- [ogive::round::height]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.height (v : Std.U64) : Result Std.U64 := do
  let s ← lift (Array.to_slice round.HEIGHT)
  let i := Slice.len s
  round.height_loop { start := 0#usize, «end» := i } v 0#u64

/-- [ogive::round::power_over]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.power_over (d : Std.U64) : Result Std.U128 := do
  let d1 ← lift (core.convert.num.FromU128U64.from d)
  let top ← 1#u128 <<< 91#i32
  let i ← top / d1
  let i1 ← i <<< 64#i32
  let i2 ← top % d1
  let i3 ← i2 <<< 64#i32
  let i4 ← i3 / d1
  i1 + i4

/-- [ogive::round::{ogive::round::Grid}::new]:
    Source: 'ogive/src/round.rs' -/
def _root_.ogive.round.Grid.new (row : params.Row) : Result round.Grid := do
  let i ← lift (core.convert.num.FromU64U32.from row.grid)
  let points ← 16#u64 * i
  let i1 ← params.CELL / row.grid
  let step ← lift (core.convert.num.FromU64U32.from i1)
  let side ← round.reach step row.v
  let i2 ← 2#u64 * row.v
  let kap ← round.power_over i2
  let i3 ← 1#u128 <<< 70#i32
  let i4 ← lift (core.convert.num.FromU128U64.from step)
  let i5 ← i3 / i4
  let inverse ← i5 + 1#u128
  let i6 ← step * step
  let i7 ←
    round.Grid.scale
      {
        points,
        step,
        side,
        kap,
        inverse,
        gam := 0#u128,
        lam := 0#u128,
        gam_lam := 0#u128,
        c0 := 0#u128
      } i6
  let i8 ← i7 >>> 4#i32
  let i9 ← fixed.exp_down i8 5#u32 7#usize
  let i10 ← 2#u64 * step
  let i11 ←
    round.Grid.scale
      {
        points,
        step,
        side,
        kap,
        inverse,
        gam := i9,
        lam := 0#u128,
        gam_lam := 0#u128,
        c0 := 0#u128
      } i10
  let i12 ← fixed.exp_down i11 0#u32 7#usize
  let i13 ← fixed.mul i9 i12
  let i14 ← round.height row.v
  let i15 ← lift (core.convert.num.FromU128U64.from i14)
  let i16 ← i15 <<< 63#i32
  let i17 ← step * step
  let i18 ←
    round.Grid.scale
      {
        points,
        step,
        side,
        kap,
        inverse,
        gam := i9,
        lam := i12,
        gam_lam := i13,
        c0 := 0#u128
      } i17
  let i19 ← i18 >>> 6#i32
  let i20 ← fixed.exp_down i19 4#u32 7#usize
  let i21 ← fixed.mul i16 i20
  ok
    {
      points,
      step,
      side,
      kap,
      inverse,
      gam := i9,
      lam := i12,
      gam_lam := i13,
      c0 := i21
    }

end ogive
