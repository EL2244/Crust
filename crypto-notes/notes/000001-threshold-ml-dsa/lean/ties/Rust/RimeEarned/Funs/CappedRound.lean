-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedFixed
import Rust.RimeEarned.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::capped::round::power_over]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.power_over (d : Std.U64) : Result Std.U128 := do
  let d1 ← lift (core.convert.num.FromU128U64.from d)
  let top ← 1#u128 <<< 77#i32
  let i ← top / d1
  let i1 ← i <<< 64#i32
  let i2 ← top % d1
  let i3 ← i2 <<< 64#i32
  let i4 ← i3 / d1
  i1 + i4

/-- [rime_earned::capped::round::below]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.below (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub a b)
  i >>> 63#i32

/-- [rime_earned::capped::round::equal]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.equal (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (a ^^^ b)
  let i1 ← lift (core.num.U64.wrapping_sub i 1#u64)
  i1 >>> 63#i32

/-- [rime_earned::capped::round::pick]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.pick
  (bit : Std.U64) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← capped.fixed.mask bit
  let i1 ← lift (core.convert.num.FromU128U64.from a)
  let i2 ← lift (core.convert.num.FromU128U64.from b)
  let i3 ← capped.fixed.choose i i1 i2
  ok (UScalar.cast .U64 i3)

/-- [rime_earned::capped::round::size]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.size (x : Std.I64) : Result (Std.U64 × Std.U64) := do
  let sign ← x >>> 63#i32
  let i ← lift (x ^^^ sign)
  let i1 ← lift (core.num.I64.wrapping_sub i sign)
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← lift (sign &&& 1#i64)
  let i4 ← lift (IScalar.hcast .U64 i3)
  ok (i2, i4)

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::scale]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.scale
  (self : capped.round.Grid) (x : Std.U64) : Result Std.U128 := do
  let i ← lift (core.convert.num.FromU128U64.from x)
  let i1 ← self.kap >>> 64#i32
  let high ← lift (core.num.U128.wrapping_mul i i1)
  let i2 ← lift (core.convert.num.FromU128U64.from x)
  let i3 ← lift (self.kap &&& 18446744073709551615#u128)
  let low ← lift (core.num.U128.wrapping_mul i2 i3)
  let i4 ← 64#u32 - self.shift
  let i5 ← high <<< i4
  let i6 ← low >>> self.shift
  ok (core.num.U128.wrapping_add i5 i6)

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::new]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.new
  (points : Std.U64) (step : Std.U64) (unit : Std.U64) (side : Std.Usize)
  (c : Std.U64) (kap : Std.U128) (shift : Std.U32) :
  Result capped.round.Grid
  := do
  let i ← 1#u128 <<< 70#i32
  let i1 ← lift (core.convert.num.FromU128U64.from step)
  let i2 ← i / i1
  let inverse ← i2 + 1#u128
  let side1 ← lift (UScalar.cast .U64 side)
  let i3 ← step * step
  let i4 ←
    capped.round.Grid.scale
      {
        points,
        step,
        unit,
        side := side1,
        kap,
        shift,
        inverse,
        gam := 0#u128,
        lam := 0#u128,
        gam_lam := 0#u128,
        c0 := 0#u128
      } i3
  let i5 ← i4 >>> 4#i32
  let i6 ← capped.fixed.exp_down i5 5#u32 7#usize
  let i7 ← 2#u64 * unit
  let i8 ← i7 * step
  let i9 ←
    capped.round.Grid.scale
      {
        points,
        step,
        unit,
        side := side1,
        kap,
        shift,
        inverse,
        gam := i6,
        lam := 0#u128,
        gam_lam := 0#u128,
        c0 := 0#u128
      } i8
  let i10 ← capped.fixed.exp_down i9 0#u32 7#usize
  let i11 ← capped.fixed.mul i6 i10
  let i12 ← lift (core.convert.num.FromU128U64.from c)
  let i13 ← i12 <<< 63#i32
  let i14 ← step * step
  let i15 ←
    capped.round.Grid.scale
      {
        points,
        step,
        unit,
        side := side1,
        kap,
        shift,
        inverse,
        gam := i6,
        lam := i10,
        gam_lam := i11,
        c0 := 0#u128
      } i14
  let i16 ← i15 >>> 6#i32
  let i17 ← capped.fixed.exp_down i16 4#u32 7#usize
  let i18 ← capped.fixed.mul i13 i17
  ok
    {
      points,
      step,
      unit,
      side := side1,
      kap,
      shift,
      inverse,
      gam := i6,
      lam := i10,
      gam_lam := i11,
      c0 := i18
    }

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::coarse]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.coarse
  (row : params.Row) : Result capped.round.Grid := do
  let i ← lift (core.convert.num.FromU64U32.from row.l)
  let points ← 16#u64 * i
  let i1 ← params.Row.coarse_step row
  let step ← lift (core.convert.num.FromU64U32.from i1)
  let i2 ← lift (core.convert.num.FromU128U64.from row.ba)
  let i3 ← i2 <<< 113#i32
  capped.round.Grid.new points step 1#u64 row.ha row.ca i3 27#u32

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::fine]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.fine (row : params.Row) : Result capped.round.Grid := do
  let i ← row.l * row.ratio
  let i1 ← lift (core.convert.num.FromU64U32.from i)
  let points ← 16#u64 * i1
  let i2 ← params.Row.fine_step row
  let i3 ← lift (core.convert.num.FromU64U32.from i2)
  let step ← row.bb * i3
  let i4 ← row.bb - row.ba
  let i5 ← capped.round.power_over i4
  capped.round.Grid.new points step row.bb row.hb row.cb i5 55#u32

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::signed]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.signed
  (self : capped.round.Grid) (x : Std.I64) (r : Std.U32) (s : Std.U32)
  (n : Std.Usize) :
  Result (Std.U128 × Std.U128)
  := do
  let (x1, negative) ← capped.round.size x
  let i ← capped.round.Grid.scale self x1
  let i1 ← i >>> r
  let (up, down) ← capped.fixed.exp_both i1 s n
  let i2 ← capped.fixed.mask negative
  let i3 ← lift (up ^^^ down)
  let swap ← lift (i2 &&& i3)
  let i4 ← lift (up ^^^ swap)
  let i5 ← lift (down ^^^ swap)
  ok (i4, i5)

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::side]: loop body 0:
    Source: 'rime-earned/src/capped/round.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.round.Grid.impl.side_loop.body
  (i : Std.U128) (cx : Std.U64) (i1 : Std.U128) (i2 : Std.U128)
  (coin : Std.U128) (iter : core.ops.range.Range Std.U64)
  (count : capped.round.Count) (w : Std.U128) (a : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × capped.round.Count ×
    Std.U128 × Std.U128) capped.round.Count)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done count)
  | some i3 =>
    let i4 ← w >>> 31#i32
    let i5 ← lift (core.num.U128.wrapping_add count.sum i4)
    let i6 ← lift (core.num.U128.wrapping_sub coin i5)
    let i7 ← i6 >>> 127#i32
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← lift (i8 ^^^ 1#u64)
    let i10 ← lift (core.num.U64.wrapping_add count.passed i9)
    let w1 ← capped.fixed.mul w a
    let i11 ← i3 + 1#u64
    let i12 ← capped.round.equal cx i11
    let i13 ← capped.fixed.mask i12
    let next ← capped.fixed.choose i13 i2 i
    let i14 ← i3 + 2#u64
    let i15 ← capped.round.equal cx i14
    let i16 ← capped.fixed.mask i15
    let i17 ← capped.fixed.choose i16 i1 next
    let a1 ← capped.fixed.mul a i17
    ok (cont (iter1, { sum := i5, passed := i10 }, w1, a1))

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::side]: loop 0:
    Source: 'rime-earned/src/capped/round.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.round.Grid.impl.side_loop
  (iter : core.ops.range.Range Std.U64) (i : Std.U128) (cx : Std.U64)
  (i1 : Std.U128) (i2 : Std.U128) (coin : Std.U128)
  (count : capped.round.Count) (w : Std.U128) (a : Std.U128) :
  Result capped.round.Count
  := do
  loop
    (fun (iter1, count1, w1, a1) => capped.round.Grid.impl.side_loop.body i cx
      i1 i2 coin iter1 count1 w1 a1)
    (iter, count, w, a)

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::side]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.impl.side
  (self : capped.round.Grid) (w : Std.U128) (a : Std.U128) (cx : Std.U64)
  (gap : capped.round.Gap) (coin : Std.U128) (count : capped.round.Count) :
  Result capped.round.Count
  := do
  let i ← capped.round.equal cx 0#u64
  let first ← capped.fixed.mask i
  let i1 ← capped.round.equal cx 1#u64
  let second ← capped.fixed.mask i1
  let i2 ← capped.fixed.ONE
  let i3 ← capped.fixed.choose first gap.down i2
  let w1 ← capped.fixed.mul w i3
  let i4 ← capped.fixed.ONE
  let i5 ← capped.fixed.choose second gap.down i4
  let i6 ← capped.fixed.choose first self.lam i5
  let a1 ← capped.fixed.mul a i6
  capped.round.Grid.impl.side_loop { start := 0#u64, «end» := self.side }
    self.gam cx gap.into gap.past coin count w1 a1

/-- [rime_earned::capped::round::{rime_earned::capped::round::Grid}::round]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.Grid.round
  (self : capped.round.Grid) (centre : Std.U64) (coin : Std.U128) :
  Result (Std.I32 × Std.U64)
  := do
  let i ← lift (core.convert.num.FromU128U64.from centre)
  let i1 ← lift (core.num.U128.wrapping_mul i self.inverse)
  let i2 ← i1 >>> 70#i32
  let whole ← lift (UScalar.cast .U64 i2)
  let i3 ← capped.round.equal whole self.points
  let k0 ← lift (core.num.U64.wrapping_sub whole i3)
  let i4 ← lift (core.num.U64.wrapping_mul k0 self.step)
  let s ← lift (core.num.U64.wrapping_sub centre i4)
  let i5 ← s <<< 1#i32
  let i6 ← lift (core.num.U64.wrapping_sub i5 self.step)
  let t ← lift (UScalar.hcast .I64 i6)
  let i7 ← lift (UScalar.hcast .I64 self.step)
  let i8 ← lift (core.num.I64.wrapping_mul t i7)
  let (p, m) ← capped.round.Grid.signed self i8 5#u32 4#u32 5#usize
  let i9 ← lift (core.num.I64.wrapping_mul t t)
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← capped.round.Grid.scale self i10
  let i12 ← i11 >>> 6#i32
  let i13 ← capped.fixed.exp_down i12 4#u32 4#usize
  let w ← capped.fixed.mul self.c0 i13
  let i14 ← self.points - 1#u64
  let above ← lift (core.num.U64.wrapping_sub i14 k0)
  let under ← lift (core.num.U64.wrapping_add k0 1#u64)
  let up ← capped.round.below above self.side
  let cu ← capped.round.pick up above self.side
  let i15 ← capped.round.below under self.side
  let cd ← capped.round.pick i15 under self.side
  let i16 ← lift (core.num.U64.wrapping_sub self.step s)
  let i17 ← lift (core.num.U64.wrapping_mul cu self.step)
  let i18 ← lift (core.num.U64.wrapping_add i16 i17)
  let i19 ← lift (core.num.U64.wrapping_mul cd self.step)
  let i20 ← lift (core.num.U64.wrapping_add s i19)
  let y ← capped.round.pick up i18 i20
  let i21 ← lift (core.num.U64.wrapping_mul y 2#u64)
  let i22 ← lift (core.num.U64.wrapping_add i21 self.unit)
  let i23 ← lift (core.num.U64.wrapping_mul i22 self.unit)
  let z ← lift (UScalar.hcast .I64 i23)
  let (tp, tm) ← capped.round.Grid.signed self z 0#u32 0#u32 3#usize
  let i24 ← capped.fixed.mul self.gam tm
  let i25 ← capped.fixed.mul self.gam_lam tp
  let i26 ← capped.fixed.mul w m
  let i27 ← capped.fixed.mul self.gam m
  let i28 ← capped.fixed.mul i27 m
  let count ←
    capped.round.Grid.impl.side self i26 i28 cd
      { down := tm, into := i24, past := i25 } coin
      { sum := 0#u128, passed := 0#u64 }
  let i29 ← capped.fixed.mul w p
  let i30 ← capped.fixed.mul self.gam p
  let i31 ← capped.fixed.mul i30 p
  let count1 ←
    capped.round.Grid.impl.side self i29 i31 cu
      { down := tm, into := i24, past := i25 } coin count
  let i32 ← capped.round.below count1.passed self.side
  let i33 ← lift (core.num.U64.wrapping_sub k0 count1.passed)
  let i34 ← lift (core.num.U64.wrapping_add k0 1#u64)
  let i35 ← lift (core.num.U64.wrapping_add i34 count1.passed)
  let i36 ← lift (core.num.U64.wrapping_sub i35 self.side)
  let k ← capped.round.pick i32 i33 i36
  let i37 ← lift (UScalar.hcast .I32 k)
  let i38 ← 2#u64 * self.side
  let i39 ← capped.round.equal count1.passed i38
  ok (i37, i39)

/-- [rime_earned::capped::round::point]:
    Source: 'rime-earned/src/capped/round.rs' -/
def _root_.rime_earned.capped.round.point
  (k : Std.I32) (step : Std.U32) (points : Std.U32) : Result Std.I32 := do
  let i ← lift (UScalar.hcast .I32 points)
  let i1 ← i - 1#i32
  let i2 ← lift (core.num.I32.wrapping_sub i1 k)
  let «over» ← i2 >>> 31#i32
  let i3 ← lift (UScalar.hcast .I32 step)
  let i4 ← lift (core.num.I32.wrapping_mul k i3)
  let i5 ← k >>> 31#i32
  let i6 ← lift (core.num.I32.wrapping_add i4 i5)
  ok (core.num.I32.wrapping_sub i6 «over»)

end rime_earned
