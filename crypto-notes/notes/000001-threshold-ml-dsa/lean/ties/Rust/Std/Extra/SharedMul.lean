import Aeneas
/-! # The product of a borrowed usize and a usize -/
open Aeneas Aeneas.Std Result
/-- It panics on overflow. -/
def Shared0Usize.Insts.CoreOpsArithMulUsizeUsize.mul (x y : Usize) : Result Usize := x * y
