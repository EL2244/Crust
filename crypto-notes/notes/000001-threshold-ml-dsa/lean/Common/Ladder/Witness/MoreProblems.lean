import Common.Ladder.Proof.Telling
import Common.Ladder.Proof.Hinted
/-! # The further problems are not won for free, and not closed to every solver

Controls for the assumptions of `Common/Seeded`, for Hint-MLWE, MLWE with a rounded secret, SelfTargetMSIS with one oracle and
key-only forgery. `Witness/Problems` has the other problems. -/
namespace Common.Ladder.Problems
theorem tells : Tells := tells_hold
theorem generators : Generators := generators_hold
theorem circles : Circles := circles_hold
theorem expands : Expands := expands_hold
theorem publishedMsis : PublishedMsis := publishedMsis_holds
theorem blindHints : BlindHints := blindHints_hold
theorem hintsShow : HintsShow := hintsShow_hold
theorem hintDraws : HintDraws := hintDraws_hold
theorem rounded : Rounded := rounded_holds
theorem fitsOne : FitsOne := fitsOne_holds
theorem keyIsRead : KeyIsRead := keyIsRead_holds
theorem lowIsHidden : LowIsHidden := lowIsHidden_holds
end Common.Ladder.Problems
