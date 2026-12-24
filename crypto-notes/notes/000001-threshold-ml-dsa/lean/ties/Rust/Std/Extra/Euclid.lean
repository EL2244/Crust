import Aeneas
/-! # div_euclid and abs at i64 -/
open Aeneas Aeneas.Std Result
/-- i64::div_euclid: the quotient whose rest is not negative. It panics on a divisor of zero, and on the least value over -1. -/
def core.num.I64.div_euclid (x y : I64) : Result I64 :=
  if y.val = 0 ∨ (x.val = I64.min ∧ y.val = -1) then fail .panic else IScalar.tryMk .I64 (x.val / y.val)
/-- i64::abs. It panics on the least value. -/
def core.num.I64.abs (x : I64) : Result I64 := if x.val < 0 then -. x else ok x
