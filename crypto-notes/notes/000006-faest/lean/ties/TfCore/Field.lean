import TfCore.Funs
import Potluck.Spec.Protocol
/-! # Models of the multiplicative functions of `Gf128` -/
open Aeneas Aeneas.Std Result Faest

namespace tf_core.gf128.Gf128
def ONE : Result Gf128 := ok 1
def Insts.CoreOpsArithMulGf128Gf128.mul (x y : Gf128) : Result Gf128 := ok (x * y)
def Insts.CoreCmpPartialEqGf128.eq (x y : Gf128) : Result Bool := ok (decide (x = y))
def inverse (x : Gf128) : Result Gf128 := ok (GF.inverse x)
def dot {N : Usize} (a b : Std.Array Gf128 N) : Result Gf128 := ok (List.zipWith (· * ·) a.val b.val).sum
end tf_core.gf128.Gf128
