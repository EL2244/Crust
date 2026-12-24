import MoulinProg.NamesRustK
/-! The names in each procedure of the printed program, part 4. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf Threshold.Lang.Rust
theorem good3a : (part 2 (part 4 allL 3) 0).all good = true := by decide +kernel
theorem good3b : (part 2 (part 4 allL 3) 1).all good = true := by decide +kernel
theorem good3 : (part 4 allL 3).all good = true := halves good3a good3b
end Threshold.MoulinProg
