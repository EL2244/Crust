import Glaze.Game.Proof.Generated.WireSealsTop
import Glaze.Game.Proof.Generated.WireSealsUnfolds
import Glaze.Game.Proof.Generated.WireSealsFollows
import Glaze.Game.Proof.Generated.WireSealsWatches
import Glaze.Game.Proof.Generated.WireSealsSane
import Glaze.Game.Proof.Generated.WireSealsGuards
import Glaze.Game.Proof.Generated.WireSealsLogs
import Glaze.Game.Proof.Generated.WireSealsCosts
import Glaze.Game.Proof.Generated.WireSealsHides
import Glaze.Game.Proof.Generated.WireSealsParts
import Glaze.Game.Proof.Generated.WireSealsChannels
import Glaze.Game.Proof.Generated.WireSealsFolds
/-! # Pads and masks under hashed keys act as ideal channels -/
namespace Glaze.Game.Generated
open Seal

theorem seals : Seals :=
  seals_of unfolds (follows_of keeps) watches (guards_of keeps) (logs_of keeps) costs hides parts shows channels folds

end Glaze.Game.Generated
