import NistP.GoSmall.Check.Trios
import NistP.GoSmall.Asm.NeonCode
import Isa.Realizable
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Kernel.Loops
/-! # What the modules share that run the checks on arm64 in the kernel: the tables of the program -/
namespace NistP.GoSmall.Asm
open NistP.Kernel Isa.Kernel

run_meta M.run (unsafe (programTables ``neon))
run_meta M.run (unsafe (programTables ``armv8))

end NistP.GoSmall.Asm
