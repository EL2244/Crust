import NistP.Small.Cpu.Main
/-! # The programs for detection in the crate, and for what is dropped -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000

written asks.rustX86 : Program := asking smallX86 "@detect"
written asks.rustA64 : Program := asking smallA64 "@detect"

def both : List String := [smallX86, smallA64]
def zeros (m : ℕ) : Fn := ⟨m, [], .replicate (m + 1) (.c 0)⟩
written drops : List (ℕ × Program) := both.flatMap fun t => [48, 66].map fun L => (L, dropping t L)
written peers : List Program := both.flatMap fun t => [48, 66].map fun L => dropping t L 6 (8 * Rust.peerRoom)

end NistP.Small.Cpu
