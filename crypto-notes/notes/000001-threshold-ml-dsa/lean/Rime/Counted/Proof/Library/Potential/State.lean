import Rime.Counted.Proof.Library.Potential.Kept
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace Cost.Chain
open Classical Function Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open scoped ENNReal

instance : Sized (.num true.toNat) 2 := ⟨le_rfl⟩
instance : Sized (.num false.toNat) 1 := ⟨le_rfl⟩

end Cost.Chain
