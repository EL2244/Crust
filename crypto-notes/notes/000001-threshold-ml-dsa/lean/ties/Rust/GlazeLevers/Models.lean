import Rust.Std.Funs
/-! # i128::abs -/
open Aeneas Aeneas.Std Result
namespace glaze_lasting_levers

/-- i128::abs. It panics on the least value. -/
def core.num.I128.abs (x : I128) : Result I128 := if x.val < 0 then -. x else ok x

end glaze_lasting_levers
