import NistP.GoSmall.Asm.EvalAvx2
import NistP.GoSmall.Check.Find30
import NistP.Kernel.For.Covers
import NistP.GoSmall.Asm.Runs.Divide58From0
import NistP.GoSmall.Asm.Runs.Divide58From27
import NistP.GoSmall.Asm.Runs.Divide58From39
import NistP.GoSmall.Asm.Runs.Divide58From47
import NistP.GoSmall.Asm.Runs.Divide58From54
import NistP.GoSmall.Asm.Divide30
/-! # The check of divide30 with 58 passes and the exit -/
namespace NistP.GoSmall.Asm.Runs
open Isa Divide30
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem divide58Shown : ∃ c k ks hs, passOk avx2 c k = true ∧ divideOk avx2 c 58 true ks hs = true := by
  have pass : passOk avx2 (value% (passFind avx2).1) (value% (passFind avx2).2) = true := by kernel_decide
  have head : headOk avx2 (divide30Call avx2.data.length (Divide.label avx2 "divide30") · 58 true) (divideRest avx2 58 true) 169 88 (value% (divideHeads avx2 58 true)) = true := by kernel_decide
  exact (From.ok (From.part exits58_0 (by kernel_rfl) (From.part exits58_27 (by kernel_rfl) (From.part exits58_39 (by kernel_rfl) (From.part exits58_47 (by kernel_rfl) (From.part exits58_54 (by kernel_rfl) From.none))))) (by decide) head).elim fun ks h => ⟨_, _, ks, _, pass, h⟩

end NistP.GoSmall.Asm.Runs
