import NistP.Small.Cpu.Values
/-! # The values of fastp_cpu on x86-64 -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: fastp_cpu returns a value of `ranges`. -/
theorem cpu_ranges : Ranges asks.cX86 := ranged (by walks [] Plot.fan)

end NistP.Small.Cpu
