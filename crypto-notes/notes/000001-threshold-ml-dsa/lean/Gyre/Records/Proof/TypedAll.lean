import Gyre.Records.Proof.TypedCount
import Gyre.Records.Proof.TypedRoute
import Gyre.Records.Proof.TypedShape
import Gyre.Records.Proof.TypedCoreKeeps
import Gyre.Records.Proof.TypedCoreApart
import Gyre.Records.Proof.TypedFollow
import Gyre.Records.Proof.TypedDeal
import Gyre.Records.Proof.TypedTest
import Gyre.Records.Proof.TypedMoveA
import Gyre.Records.Proof.TypedMoveAOuter
import Gyre.Records.Proof.TypedMoveAStart
import Gyre.Records.Proof.TypedMoveB
import Gyre.Records.Proof.TypedMoveC
import Gyre.Records.Proof.TypedReceive
/-! # Typed inputs: the claim holds -/
namespace Gyre.Records.Typed
open Gyre.Engine (Suite)
theorem reroutes : Reroutes := reroutes_of keeps oneToOne
theorem follows {Γ : Suite} (G : Γ.Good) : Follows Γ :=
  follows_of keeps oneToOne (shaped_of G) fun _ _ _ _ _ _ _ _ _ _ _ _ F mv => by
    cases mv
    exacts [mirrors_draw F _ _ _ _ _ _ _, mirrors_start F _ _ _ _, mirrors_receive F _ _ _ _ _ _ _ _ _, mirrors_deal F _ _ _ _,
      mirrors_test F _ _ _ _ _ _, mirrors_answer F _ _ _, mirrors_parts F _ _, mirrors_sums F _ _, mirrors_coin F _, mirrors_vouch F _,
      mirrors_pass F _ _, mirrors_release F _, mirrors_take F _ _ _, mirrors_message F _ _ _, mirrors_vote F _, mirrors_disclose F _ _,
      mirrors_attest F _ _, mirrors_approve F _ _, mirrors_endorse F _ _ _ _, mirrors_certify F _ _, mirrors_status _]
theorem reads_holds {Γ : Suite} (G : Γ.Good) : Reads Γ := reads_of reroutes (follows G) counts
end Gyre.Records.Typed
