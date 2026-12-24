import MoulinCores.Proof.Moment.Program

/-! # The program, run on ranges of cells -/
namespace MoulinCores.Moment
set_option maxRecDepth 100000
theorem run_0 : run near 10 (193000 * 2 ^ 421) 100 0 0 = true := by decide +kernel
theorem run_1000 : run near 20 (1700 * 2 ^ 421) 60 1000 0 = true := by decide +kernel
theorem run_2200 : run near 4 (32500 * 2 ^ 421) 50 2200 0 = true := by decide +kernel
end MoulinCores.Moment
