import MoulinCores.Proof.Moment.Program

/-! # The program, run on ranges of cells -/
namespace MoulinCores.Moment
set_option maxRecDepth 100000
theorem run_2400 : run near 2 (247000 * 2 ^ 421) 100 2400 0 = true := by decide +kernel
theorem run_2600 : run near 2 (173500 * 2 ^ 421) 100 2600 0 = true := by decide +kernel
end MoulinCores.Moment
