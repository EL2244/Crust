import Gyre.Keyed.Proof.FollowEnd
import Gyre.Keyed.Proof.FollowPlain
import Gyre.Keyed.Proof.FollowNext
import Gyre.Keyed.Proof.FollowTags
import Gyre.Keyed.Proof.FollowGive
import Gyre.Keyed.Proof.FollowParts
import Gyre.Keyed.Proof.FollowFlat
import Gyre.Keyed.Proof.FollowDeal
import Gyre.Keyed.Proof.FollowTest
/-! # All moves keep game 4 and the simulator tied -/
namespace Gyre.Keyed
open Gyre.Engine

theorem steps {Γ : Suite} (G : Γ.Good) : Steps Γ := by
  rintro p π enc H E z keys ω g - - hr inj (x | mv) s s' t - T nb
  · exact step_oracle T x
  cases mv
  case enrol => exact step_enrol inj T _ _ _
  case start => exact step_start inj T nb _ _
  case deal => exact couples_deal inj T _ _ _ _ _
  case test => exact couples_test hr inj T _ _ _ _ _
  case answer => exact step_answer G inj T nb _ _ _
  case parts => exact step_parts G T nb _ _
  case sums => exact step_sums G inj T nb _ _
  case coin => exact step_coin G inj T nb _
  case vouch => exact step_vouch G inj T nb _
  case pass => exact step_pass G inj T nb _ _
  case release => exact step_release G inj T nb _
  case take => exact step_take G inj T nb _ _ _
  case message => exact step_message G inj T nb _ _
  case vote => exact step_vote G inj T nb _
  case disclose => exact step_disclose G inj T nb _ _
  case attest => exact step_attest G inj T nb _ _
  case status => exact step_status inj T _
theorem follows {Γ : Suite} (G : Γ.Good) : Follows Γ := follows_of (flattens Γ) (tracks_of (steps G))
end Gyre.Keyed
