import MoulinHelped.Threshold.Proof.Claims
import MoulinHelped.Threshold.Proof.Win
/-! # The theorems in the common threshold game -/
namespace MoulinHelped.Threshold
theorem in_our_game : InOurGame := Forms.inOurGame
theorem unforgeable : Unforgeable := Forms.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Forms.quantum
theorem unforgeable_from_standard : UnforgeableFromStandard := Forms.standard
theorem counted : Counted := Forms.counted
theorem forger_is_algorithm : ForgerIsAlgorithm := Forms.algorithm
theorem refuses_no_move : Converse := converse
theorem key_is_born : KeyIsBorn := keyIsBorn
theorem can_be_won : Winnable := winnable
end MoulinHelped.Threshold
