import Glaze.Game.Proof.Untested.Join
import Glaze.Game.Proof.Untested.Copies
import Glaze.Game.Proof.Untested.Relay
import Glaze.Game.Proof.Untested.Pool
import Glaze.Game.Proof.Untested.Moment
import Glaze.Game.Proof.Untested.Near
import Glaze.Game.Proof.Untested.Small
import Glaze.Game.Proof.Untested.Squares
import Glaze.Game.Proof.Untested.Narrow
import Glaze.Game.Proof.Untested.Twice
import Glaze.Game.Proof.Untested.StrictJoin
import Glaze.Game.Proof.Untested.StrictPool
import Glaze.Game.Proof.Untested.Rest
import Glaze.Game.Proof.Untested.StrictNarrow
import Glaze.Game.Proof.Untested.StrictSquares
import Glaze.Game.Proof.Untested.StrictNear
import Glaze.Game.Proof.Untested.Liar
import Glaze.Game.Proof.Untested.Differs
import Glaze.Game.Proof.Untested.TwiceStrict
import Glaze.Game.Proof.Untested.Often
import JointTest.Share.Main
/-! # Glaze: the controls that drop the window, the check of proofs or the single use of a block -/
namespace Glaze.Game.Untested
open Proof

theorem allKept : AllKept := Proof.allKept
theorem playable : Playable := Proof.playable
theorem probes : Probes := probes_of relays askGives
theorem answered : Answers := answers' (bareNear nearCentred)
theorem notRejected : Unrejected := unrejected'
theorem meanShows : MeanShows := Proof.meanShows
theorem momentExceeds : MomentExceeds := Proof.momentExceeds
theorem priceExceeded : PriceExceeded := Proof.priceExceeded roots
theorem steersOften : SteersOften := steersOften_of JointTest.share
theorem variedShow : VariedShow := variedShow_of relays askGives (bareNear nearCentred) (centredSolves cosetMgf) keySmall
theorem keyShown : KeyShown := keyShown_of relays askGives (bareNear nearCentred) (centredSolves cosetMgf) keySmall cosetMgf rarelyNarrow
theorem reuseShows : ReuseShows := reuseShows_of relays twiceGives (twiceRate exactOne) keySmall
theorem differs : Differs := differs'
theorem reuseFinds : ReuseFinds := reuseFinds_of reuseShows
theorem readsNoPiece : ReadsNoPiece := Proof.readsNoPiece
theorem restPasses : RestPasses := Proof.restPasses
theorem variedIdle : VariedIdle := variedIdle_of relays strictGives strictNear thinnedSolves keySmall
theorem landsOnHanded : LandsOnHanded := landsOnHanded_of relays strictGives strictNear thinnedSolves keySmall rarelyNarrowAt
theorem keyMissed : KeyMissed := keyMissed_of relays strictGives strictNear thinnedSolves keySmall rarelyNarrowAt Proof.restPasses
theorem reuseRefused : ReuseRefused := reuseRefused_of relays
theorem reuseMissed : ReuseMissed := reuseMissed_of relays
theorem sameLiar : SameLiar := Proof.sameLiar
theorem liarRare : LiarRare := Proof.liarRare keySmall
theorem liarIdle : LiarIdle := Proof.liarIdle thinnedSolves keySmall
theorem liarLands : LiarLands := Proof.liarLands thinnedSolves keySmall rarelyNarrowAt
theorem liarMisses : LiarMisses := Proof.liarMisses thinnedSolves keySmall rarelyNarrowAt Proof.restPasses

end Glaze.Game.Untested
