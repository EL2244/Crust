import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Again
import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Finite
import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Control
import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Won
import Refine.MoulinSealedBound.AdaptiveMoves.Main
/-! # The theorems for a fall that shows the translated state of the code -/
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
theorem passes : Passes := passes_of stillPart
theorem determined : Determined := determined_holds
theorem replays_of_step : FromOnce := fromOnce_holds
theorem replays_met : SomeCount := someCount_holds
theorem once_met : SomeCountOnce := someCountOnce_holds
theorem whole_transfer : Transfer := transfer_of passes AdaptiveMoves.transfer
theorem needs_calls : NeedsCalls := needsCalls_holds
theorem whole_won : Whole.CanBeWon := canBeWon_holds
/-! The next four rest on a premise that is not shown at a count where they have content. The last holds by definition. -/
theorem unforgeable : Unforgeable := unforgeable_of passes AdaptiveMoves.unforgeable
theorem secret : Secret := secret_of passes AdaptiveMoves.secret
theorem unforgeable_quantum : UnforgeableQuantum := unforgeableQuantum_of passes AdaptiveMoves.unforgeable_quantum
theorem secret_quantum : SecretQuantum := secretQuantum_of passes AdaptiveMoves.secret_quantum
theorem fall_reads : Reads := reads_holds
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
