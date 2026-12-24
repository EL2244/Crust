import NistP.Small.Listed.Cases
import NistP.Small.Whole.Detected.Sve384Secret67868
import NistP.Small.Whole.Detected.Sve384Function3x67868
/-! # Controls: what is missing is seen -/
namespace NistP.Small.Listed
open NistP.Small.Text NistP.Small.Cpu

/-- A class that spans two sets, or a list without a value. -/
#control spans : ((setsOf "ifma521").any (fun k => meets k 65569 && k.fixed.all fun e => (81953 : ℕ).testBit e.2.2.2) || exact.all fun k => k.want != 330012 || (tunedA64.erase 330012).contains k.want.toNat) = false

/-- error: Unknown constant `NistP.Small.Text.Sve384.Detected.function0_330012_0` -/
#guard_msgs in all_detected "sve384"

end NistP.Small.Listed
