import Aeneas
/-! # saturating_mul, abs_diff, div_ceil and count_ones at more widths -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
def core.num.U64.saturating_mul (x y : U64) : Result U64 := ok ⟨BitVec.ofNat _ (min (x.val * y.val) U64.max)⟩
def core.num.Usize.saturating_mul (x y : Usize) : Result Usize := ok ⟨BitVec.ofNat _ (min (x.val * y.val) Usize.max)⟩
def core.num.U32.saturating_mul (x y : U32) : Result U32 := ok ⟨BitVec.ofNat _ (min (x.val * y.val) U32.max)⟩
def core.num.U64.abs_diff (x y : U64) : Result U64 := ok ⟨BitVec.ofNat _ (x.val - y.val + (y.val - x.val))⟩
def core.num.Usize.abs_diff (x y : Usize) : Result Usize := ok ⟨BitVec.ofNat _ (x.val - y.val + (y.val - x.val))⟩
/-- u64::div_ceil panics on a divisor of zero. -/
def core.num.U64.div_ceil (x y : U64) : Result U64 :=
  if y.val = 0 then fail .divisionByZero else ok ⟨BitVec.ofNat _ ((x.val + y.val - 1) / y.val)⟩
def core.num.U16.count_ones (x : U16) : Result U32 := ok ⟨BitVec.ofNat 32 ((List.range 16).filter x.val.testBit).length⟩
def core.num.U8.count_ones (x : U8) : Result U32 := ok ⟨BitVec.ofNat 32 ((List.range 8).filter x.val.testBit).length⟩
