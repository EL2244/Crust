import Glaze.Centred.Proof.Plants.Top
import Glaze.Centred.Proof.Plants.Pays
import Glaze.Centred.Proof.Plants.Costs
import Glaze.Centred.Proof.Plants.Follows
import Glaze.Centred.Proof.Plants.Locks
import Glaze.Centred.Proof.Plants.Forges
import Glaze.Centred.Proof.Plants.Clashes
import Glaze.Centred.Proof.Plants.Seeds
import Glaze.Centred.Proof.Plants.Roots
import Glaze.Centred.Proof.Plants.Ordered
import Glaze.Centred.Proof.Plants.Sounds
import Glaze.Centred.Proof.Plants.Commits
import Glaze.Centred.Proof.Plants.Writes
import Glaze.Centred.Proof.Plants.Masks
import Glaze.Centred.Proof.Plants.Names
import Glaze.Centred.Proof.Plants.Sessions
import Glaze.Centred.Proof.Plants.Spread
import Glaze.Centred.Proof.Plants.Rare
import Glaze.Centred.Proof.Plants.Folds
/-! # Key generation in five rounds gives no more than shifted deals -/
namespace Glaze.Game.Generated
open Plants

theorem plants : Plants :=
  plants_of pays costs Follow.follows locks forges clashes seeds roots ordered sounds commits writes Plants.masks names sessions Plants.spread rare folds

end Glaze.Game.Generated
