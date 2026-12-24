import Rust.SeedEngineLink.Types
import Rust.Std.Funs
import Rust.Std.Extra.PowerOfTwo
import Rust.SeedEnginePlan.Types
/-! # Calls of the standard library that the link makes -/
open Aeneas Aeneas.Std Result

namespace seed_engine
/-- black_box on a loan returns its argument and the end of the loan. -/
def core.hint.black_box {T : Type} (x : T) : Result (T × (T → T)) := ok (x, id)
end seed_engine
