import Ml87.Glaze.Centred.Proof.Plants.Top
import Ml87.Glaze.Centred.Proof.Plants.Pays
import Ml87.Glaze.Centred.Proof.Plants.Costs
import Ml87.Glaze.Centred.Proof.Plants.Follows
import Ml87.Glaze.Centred.Proof.Plants.Locks
import Ml87.Glaze.Centred.Proof.Plants.Forges
import Ml87.Glaze.Centred.Proof.Plants.Clashes
import Ml87.Glaze.Centred.Proof.Plants.Seeds
import Ml87.Glaze.Centred.Proof.Plants.Roots
import Ml87.Glaze.Centred.Proof.Plants.Ordered
import Ml87.Glaze.Centred.Proof.Plants.Sounds
import Ml87.Glaze.Centred.Proof.Plants.Commits
import Ml87.Glaze.Centred.Proof.Plants.Writes
import Ml87.Glaze.Centred.Proof.Plants.Masks
import Ml87.Glaze.Centred.Proof.Plants.Names
import Ml87.Glaze.Centred.Proof.Plants.Sessions
import Ml87.Glaze.Centred.Proof.Plants.Spread
import Ml87.Glaze.Centred.Proof.Plants.Rare
import Ml87.Glaze.Centred.Proof.Plants.Folds
-- A copy of `Glaze.Centred.Proof.Plants.Main` at the constants of ML-DSA-87.
/-! # Key generation in five rounds gives no more than shifted deals -/
namespace Glaze.Game.Generated
open Plants

theorem plants : Plants :=
  plants_of pays costs Follow.follows locks forges clashes seeds roots ordered sounds commits writes Plants.masks names sessions Plants.spread rare folds

end Glaze.Game.Generated
