import Refine.MoulinMajorityFull.Proof.ClaimCombinedWin
import Refine.MoulinMajorityFull.Proof.ClaimKeepsReportsKeyed
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWinCombined
import Refine.MoulinMajorityFull.Proof.ClaimSide
import Refine.MoulinMajorityFull.Proof.JoinReportKeys
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

theorem lost_of_unfiled (g : (z : Moulin.Proof.Box.Ora) → z.Ans) (aim : OnBytes.Aim) (u : Bool × Win) (d : Approvals.Hosts G) (s : State G)
    (h : SharesMisfiled d s) : fixed g (lost 0 (((aim, none, false) : End G), u, d) s) true = 1 := by
  rw [fixed_lost]
  refine bind_eq_one _ _ fun w _ => bind_eq_one _ _ fun b _ => ?_
  simp [h]

theorem win_combined (k : Kit G) (N : ℕ) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N (finEnd (G := G)) outEnd (lost 0))
    (ht : Tied k N finEnd outEnd (lost 0) X pq n hist w t) (hs : Side k N finEnd outEnd (lost 0) pq X w t)
    (o : Named G) (hl : Lost k X o w) :
    (besideFedCombined k (relayPlain k N finEnd) outEnd).won X o t := by
  obtain ⟨aim, hfin⟩ := finEnd_pure o t.1
  by_cases hm : NamesMatch t.below
  · by_cases hnd : (t.state.stored.map (·.1)).Nodup
    · exact won_mono k N finEnd outEnd X o t
        (win_one k N X pq n hist w t ht (reportsKeyed_of_matches ht hm hnd) (keyOf_of_matches hs.keysMade hm) o hl)
    · exact won_mono k N finEnd outEnd X o t
        (won_one_of k N X t o aim hfin fun u d _ => lost_of_unfiled _ aim u d t.state fun h => hnd h.1)
  · exact won_of_unmatched k N finEnd outEnd X o t _ hfin (small_tested _ t.2.1).2.1 (Or.inr hm)
end Refine.MoulinMajorityFull
