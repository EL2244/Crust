import MoulinCores.Proof.Moment.Program

/-! # The program, run on ranges of cells -/
namespace MoulinCores.Moment
set_option maxRecDepth 100000
theorem run_2800 : run edge 3 (163500 * 2 ^ 421) 100 2800 0 = true := by decide +kernel
theorem run_3100 : run edge 3 (152000 * 2 ^ 421) 100 3100 0 = true := by decide +kernel
theorem run_3400 : run edge 5 (4000 * 2 ^ 421) 60 3400 0 = true := by decide +kernel
theorem run_3700 : run edge 20 (2 * 2 ^ 421) 55 3700 0 = true := by decide +kernel
end MoulinCores.Moment
