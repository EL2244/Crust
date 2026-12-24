import MoulinProg.NamesRustK
/-! The names in each procedure of the printed program, part 3. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf Threshold.Lang.Rust
theorem good2a : (part 2 (part 4 allL 2) 0).all good = true := by decide +kernel
theorem good2b : (part 2 (part 4 allL 2) 1).all good = true := by decide +kernel
theorem good2 : (part 4 allL 2).all good = true := halves good2a good2b
end Threshold.MoulinProg
