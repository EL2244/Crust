import Gyre.Links.Proof.HashTop
import Gyre.Links.Proof.HashCount
import Gyre.Links.Proof.HashRoute
import Gyre.Links.Proof.HashFollow
import Gyre.Links.Proof.HashDeal
import Gyre.Links.Proof.HashTest
import Gyre.Links.Proof.HashMoveA
import Gyre.Links.Proof.HashMoveB
import Gyre.Links.Proof.HashMoveC
/-! # Real digests: the claim holds -/
namespace Gyre.Links.Hashed
theorem follows : Follows := follows_of keeps oneToOne fun _ _ _ _ _ _ _ _ _ _ _ F mv => by
  cases mv
  exacts [mirrors_enrol F _ _ _, mirrors_start F _ _, mirrors_deal F _ _ _ _, mirrors_test F _ _ _ _ _ _, mirrors_answer F _ _ _, mirrors_parts F _ _,
    mirrors_sums F _ _, mirrors_coin F _, mirrors_vouch F _, mirrors_pass F _ _, mirrors_release F _, mirrors_take F _ _ _,
    mirrors_message F _ _, mirrors_vote F _, mirrors_disclose F _ _, mirrors_attest F _ _]
theorem hashes : Hashes := hashes_of reroutes follows counts
end Gyre.Links.Hashed
