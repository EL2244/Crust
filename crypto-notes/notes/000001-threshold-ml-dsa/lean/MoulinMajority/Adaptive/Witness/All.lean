import MoulinMajority.Adaptive.Witness.Across
import MoulinMajority.Adaptive.Witness.Caps
import MoulinMajority.Adaptive.Witness.Early
import MoulinMajority.Adaptive.Witness.Guard
import MoulinMajority.Adaptive.Witness.Reshare
import MoulinMajority.Adaptive.Witness.Sharp
import MoulinMajority.Adaptive.Witness.Shown
import MoulinMajority.Adaptive.Witness.Tie.Top
import MoulinMajority.Adaptive.Witness.Won
/-! # The witnesses for the game with falls -/
namespace MoulinMajority.Adaptive.Witness.Top
theorem falls_bounded : FallsBounded := Witness.falls_bounded
theorem shows_share : ShowsShare := Witness.shows_share
theorem shows_all : ShowsAll := Witness.shows_all
theorem shown_share_is_no_win : ShownShareIsNoWin := Witness.shown_share_is_no_win
theorem few_points_fit_all : FewPointsFitAll := Witness.few_points_fit_all
theorem signs_across_fall : SignsAcrossFall := Witness.signs_across_fall
theorem signs_across_late_fall : SignsAcrossLateFall := Witness.signs_across_late_fall
theorem signed_is_no_win : SignedIsNoWin := Witness.signed_is_no_win
theorem caps_at_the_end : CapsAtTheEnd := Caps.caps_at_the_end
theorem hint_limit : HintLimit := Won.hint_limit
theorem can_be_won : CanBeWon := Won.can_be_won
theorem can_be_won_quantum : CanBeWonQuantum := Won.can_be_won_quantum
theorem one_fall_too_many : OneFallTooMany := Witness.one_fall_too_many
theorem thief_needs_last_fall : ThiefNeedsLastFall := Sharp.thief_needs_last_fall
theorem commits_across_fall : CommitsAcrossFall := Witness.commits_across_fall
theorem signs_after_early_fall : SignsAfterEarlyFall := Witness.signs_after_early_fall
theorem reshares_with_falls : ResharesWithFalls := Reshare.reshares_with_falls
theorem reshares_across_fall : ResharesAcrossFall := Reshare.reshares_across_fall
theorem same_move : SameMove := Witness.same_move
theorem same_game : SameGame := Witness.same_game
theorem copy_is_static : CopyIsStatic := Adaptive.copy_is_static
theorem covers_static : CoversStatic := Witness.covers_static
theorem names_met : NamesMet := Witness.names_met
end MoulinMajority.Adaptive.Witness.Top
