import MoulinHelped.Adaptive.Witness.AttemptsProof
import MoulinHelped.Adaptive.Witness.Guard
import MoulinHelped.Adaptive.Witness.InBatchSigns
import MoulinHelped.Adaptive.Witness.Pads
import MoulinHelped.Adaptive.Witness.RoundSigns
import MoulinHelped.Adaptive.Witness.Tie.Top
import MoulinHelped.Adaptive.Witness.Across
import MoulinHelped.Adaptive.Witness.Caps
import MoulinHelped.Adaptive.Witness.Early
import MoulinHelped.Adaptive.Witness.Reshare
import MoulinHelped.Adaptive.Witness.Sharp
import MoulinHelped.Adaptive.Witness.Shown
import MoulinHelped.Adaptive.Witness.TagsProof
import MoulinHelped.Adaptive.Witness.Won
/-! # The witnesses for the game with falls for helped Moulin -/
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Top
theorem falls_bounded : FallsBounded := Witness.falls_bounded
theorem shows_share : ShowsShare := Witness.shows_share
theorem shows_all : ShowsAll := Witness.shows_all
theorem shown_share_is_no_win : ShownShareIsNoWin := Witness.shown_share_is_no_win
theorem few_points_fit_all : FewPointsFitAll := Witness.few_points_fit_all
theorem shows_pads : ShowsPads := Witness.shows_pads
theorem shows_deposit : ShowsDeposit := Witness.shows_deposit
theorem fall_ends_rounds : FallEndsRounds := Witness.fall_ends_rounds
theorem signs_across_round : SignsAcrossRound := Witness.signs_across_round
theorem signs_after_fall_in_batch : SignsAfterFallInBatch := Witness.signs_after_fall_in_batch
theorem signs_across_fall : SignsAcrossFall := Witness.signs_across_fall
theorem signs_across_late_fall : SignsAcrossLateFall := Witness.signs_across_late_fall
theorem signed_is_no_win : SignedIsNoWin := Witness.signed_is_no_win
theorem caps_at_the_end : CapsAtTheEnd := Caps.caps_at_the_end
theorem attempts_at_the_end : AttemptsAtTheEnd := Witness.attempts_at_the_end
theorem hint_limit : HintLimit := Won.hint_limit
theorem can_be_won : CanBeWon := Won.can_be_won
theorem can_be_won_quantum : CanBeWonQuantum := Won.can_be_won_quantum
theorem one_fall_too_many : OneFallTooMany := Witness.one_fall_too_many
theorem thief_needs_last_fall : ThiefNeedsLastFall := Sharp.thief_needs_last_fall
theorem commits_across_fall : CommitsAcrossFall := Witness.commits_across_fall
theorem signs_after_early_fall : SignsAfterEarlyFall := Witness.signs_after_early_fall
theorem reshares_with_falls : ResharesWithFalls := Reshare.reshares_with_falls
theorem reshares_across_fall : ResharesAcrossFall := Reshare.reshares_across_fall
theorem false_share_stops : FalseShareStops := Reshare.false_share_stops
theorem same_move : SameMove := Witness.same_move
theorem early_pads : EarlyPads := Witness.early_pads
theorem same_game : SameGame := Witness.same_game
theorem copy_is_static : CopyIsStatic := Adaptive.copy_is_static
theorem covers_static : CoversStatic := Witness.covers_static
theorem names_met : NamesMet := Witness.names_met
end MoulinHelped.Adaptive.Witness.Top
