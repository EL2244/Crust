import Gyre.Records.Proof.FollowEnd
import Gyre.Records.Proof.FollowPlain
import Gyre.Records.Proof.FollowNext
import Gyre.Records.Proof.FollowTags
import Gyre.Records.Proof.FollowGive
import Gyre.Records.Proof.FollowParts
import Gyre.Records.Proof.FollowReceive
import Gyre.Records.Proof.FollowFlat
import Gyre.Records.Proof.FollowDeal
import Gyre.Records.Proof.FollowTest
/-! # All moves keep game 4 and the simulator tied -/
namespace Gyre.Records
open Gyre.Engine (Suite)

theorem steps {Γ : Suite} (G : Γ.Good) : Steps Γ := by
  refine fun p π enc H E z keys ω g hc _ hr inj => ⟨Gifted g z enc Γ H E, .start, fun x s s' t gf T₀ J₀ nb => ?_⟩
  have T : TiedAt g z (widthOf Γ H E) ω (noteAt Γ H E x s.state gf) enc s s' t := T₀.regift
  have J := J₀.note x
  refine (coupled_supp (Rel := Goal g z (widthOf Γ H E) ω (noteAt Γ H E x s.state gf) enc) ?_).mono
    (fun r r' h => h.1.imp id fun e => ⟨e.1, e.2, Gifted.step inj T₀ J₀ x r h.2.1⟩) le_rfl le_rfl
  rcases x with x | mv
  · exact step_oracle T x
  cases mv
  case enrol => exact step_enrol inj T _ _
  case draw => exact step_draw inj T _ _
  case start => exact step_start inj T nb _ _ _
  case receive => exact step_receive inj T J _ _ _ _ _
  case deal => exact couples_deal inj T _ _ _ _ _
  case test => exact couples_test hr inj T _ _ _ _ _
  case answer => exact step_answer G inj T nb _ _ _
  case parts => exact step_parts G T nb _ _
  case sums => exact step_sums G inj T nb _ _
  case coin => exact step_coin G inj T nb _
  case vouch => exact step_vouch G inj T nb _
  case pass => exact step_pass G inj T nb _ _
  case release => exact step_release G inj T nb _ (noteAt_noted ..)
  case take => exact step_take G inj T nb _ _ _
  case message => exact step_message G inj T nb _ _
  case vote => exact step_vote G inj T nb _
  case disclose => exact step_disclose G inj T nb _ _
  case attest => exact step_attest G inj T nb _ _
  case status => exact step_status inj T _
theorem follows {Γ : Suite} (G : Γ.Good) : Follows Γ := follows_of (flattens Γ) (tracks_of (steps G))
end Gyre.Records
