import MoulinProg.NamesRustK
/-! The names in each procedure of the printed program, part 1. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf Threshold.Lang.Rust
theorem good0a : (part 2 (part 4 allL 0) 0).all good = true := by decide +kernel
theorem good0b : (part 2 (part 4 allL 0) 1).all good = true := by decide +kernel
theorem good0 : (part 4 allL 0).all good = true := halves good0a good0b
end Threshold.MoulinProg
