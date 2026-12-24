import MoulinProg.NamesRustK
/-! The names in each procedure of the printed program, part 2. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf Threshold.Lang.Rust
theorem good1a : (part 2 (part 4 allL 1) 0).all good = true := by decide +kernel
theorem good1b : (part 2 (part 4 allL 1) 1).all good = true := by decide +kernel
theorem good1 : (part 4 allL 1).all good = true := halves good1a good1b
end Threshold.MoulinProg
