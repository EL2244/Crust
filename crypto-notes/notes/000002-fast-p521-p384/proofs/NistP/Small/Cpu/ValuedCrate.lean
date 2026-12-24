import NistP.Small.Cpu.Values
/-! # The values of Cpu::detect on x86-64 -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: Cpu::detect returns a value of `ranges`. -/
theorem ranges_x86 : Ranges asks.rustX86 := ranged (by walks [] Plot.fan)

end NistP.Small.Cpu
