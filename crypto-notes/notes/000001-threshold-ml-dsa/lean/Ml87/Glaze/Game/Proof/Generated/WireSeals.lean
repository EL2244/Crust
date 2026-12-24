import Ml87.Glaze.Game.Proof.Generated.WireSealsTop
import Ml87.Glaze.Game.Proof.Generated.WireSealsUnfolds
import Ml87.Glaze.Game.Proof.Generated.WireSealsFollows
import Ml87.Glaze.Game.Proof.Generated.WireSealsWatches
import Ml87.Glaze.Game.Proof.Generated.WireSealsSane
import Ml87.Glaze.Game.Proof.Generated.WireSealsGuards
import Ml87.Glaze.Game.Proof.Generated.WireSealsLogs
import Ml87.Glaze.Game.Proof.Generated.WireSealsCosts
import Ml87.Glaze.Game.Proof.Generated.WireSealsHides
import Ml87.Glaze.Game.Proof.Generated.WireSealsParts
import Ml87.Glaze.Game.Proof.Generated.WireSealsChannels
import Ml87.Glaze.Game.Proof.Generated.WireSealsFolds
-- A copy of `Glaze.Game.Proof.Generated.WireSeals` at the constants of ML-DSA-87.
/-! # Pads and masks under hashed keys act as ideal channels -/
namespace Glaze.Game.Generated
open Seal

theorem seals : Seals :=
  seals_of unfolds (follows_of keeps) watches (guards_of keeps) (logs_of keeps) costs hides parts shows channels folds

end Glaze.Game.Generated
