import Gyre.Keyed.Proof.TypedCount
import Gyre.Keyed.Proof.TypedRoute
import Gyre.Keyed.Proof.TypedShape
import Gyre.Keyed.Proof.TypedFollow
import Gyre.Keyed.Proof.TypedDeal
import Gyre.Keyed.Proof.TypedTest
import Gyre.Keyed.Proof.TypedMoveA
import Gyre.Keyed.Proof.TypedMoveAStart
import Gyre.Keyed.Proof.TypedMoveB
import Gyre.Keyed.Proof.TypedMoveC
/-! # Typed inputs: the claim holds -/
namespace Gyre.Keyed.Typed
open Gyre.Engine
theorem follows {Γ : Suite} (G : Γ.Good) : Follows Γ :=
  follows_of keeps oneToOne (shaped_of G) fun _ _ _ _ _ _ _ _ _ _ _ F mv => by
    cases mv
    exacts [mirrors_link F _ _, mirrors_record F _, mirrors_start F _ _, mirrors_deal F _ _ _ _, mirrors_test F _ _ _ _ _ _,
      mirrors_answer F _ _ _, mirrors_parts F _ _, mirrors_sums F _ _, mirrors_coin F _, mirrors_vouch F _, mirrors_pass F _ _,
      mirrors_release F _, mirrors_take F _ _ _, mirrors_message F _ _ _, mirrors_vote F _, mirrors_disclose F _ _, mirrors_attest F _ _,
      mirrors_approve F _ _, mirrors_endorse F _ _ _, mirrors_certify F _ _, mirrors_status _]
theorem reads_holds {Γ : Suite} (G : Γ.Good) : Reads Γ := reads_of reroutes (follows G) counts
end Gyre.Keyed.Typed
