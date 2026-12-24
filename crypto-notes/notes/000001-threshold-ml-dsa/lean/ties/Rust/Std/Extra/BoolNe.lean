import Aeneas
/-! # The operator != on bool, as a method of PartialEq -/
open Aeneas Aeneas.Std Result
def Bool.Insts.CoreCmpPartialEqBool.ne (a b : Bool) : Result Bool := ok (a != b)
