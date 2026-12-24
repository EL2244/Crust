import Refine.SeedEngineFirm.Proof.Honest.Round.Shows
/-! # The claims of Statement.HonestRound -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem drawsShare : DrawsShare := Round.draws_share
theorem padsCancel : Honest.PadsCancel := Round.pads_cancel
theorem coversVanish : CoversVanish := Round.covers_vanish
theorem wordsVanish : WordsVanish := Round.words_vanish
theorem roundShows : RoundShows := Round.round_shows
end Refine.SeedEngineFirm.Proof
