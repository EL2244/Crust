import NistP.GoSmall.Check.Find
import NistP.GoSmall.Asm.IfmaCode
import NistP.GoSmall.Asm.EvalArm
import Isa.Realizable
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Kernel.Loops
import NistP.Kernel.For.Covers
/-! # What the modules share that run the checks in the kernel: the tables of the two programs -/
namespace NistP.GoSmall.Asm
open NistP.Kernel Isa.Kernel

run_meta M.run (unsafe (programTables ``ifma))

end NistP.GoSmall.Asm
