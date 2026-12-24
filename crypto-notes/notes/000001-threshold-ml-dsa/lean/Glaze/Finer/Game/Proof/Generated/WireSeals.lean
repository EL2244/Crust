import Glaze.Finer.Game.Proof.Generated.WireSealsTop
import Glaze.Finer.Game.Proof.Generated.WireSealsUnfolds
import Glaze.Finer.Game.Proof.Generated.WireSealsFollows
import Glaze.Finer.Game.Proof.Generated.WireSealsWatches
import Glaze.Finer.Game.Proof.Generated.WireSealsSane
import Glaze.Finer.Game.Proof.Generated.WireSealsGuards
import Glaze.Finer.Game.Proof.Generated.WireSealsLogs
import Glaze.Finer.Game.Proof.Generated.WireSealsCosts
import Glaze.Finer.Game.Proof.Generated.WireSealsHides
import Glaze.Finer.Game.Proof.Generated.WireSealsParts
import Glaze.Finer.Game.Proof.Generated.WireSealsChannels
import Glaze.Finer.Game.Proof.Generated.WireSealsFolds
-- A copy of `Glaze.Game.Proof.Generated.WireSeals` for cells of 11 bits and more signers.
/-! # Pads and masks under hashed keys act as ideal channels -/
namespace Glaze.Game.Generated
open Seal

theorem seals : Seals :=
  seals_of unfolds (follows_of keeps) watches (guards_of keeps) (logs_of keeps) costs hides parts shows channels folds

end Glaze.Game.Generated
