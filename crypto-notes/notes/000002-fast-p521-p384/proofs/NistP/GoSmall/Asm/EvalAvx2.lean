import NistP.GoSmall.Check.Find
import NistP.GoSmall.Asm.Avx2Code
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Kernel.Loops
/-! # What the modules share that run the checks on avx2.S in the kernel: the tables of the program -/
namespace NistP.GoSmall.Asm
open NistP.Kernel Isa.Kernel

run_meta M.run (unsafe (programTables ``avx2))

end NistP.GoSmall.Asm
