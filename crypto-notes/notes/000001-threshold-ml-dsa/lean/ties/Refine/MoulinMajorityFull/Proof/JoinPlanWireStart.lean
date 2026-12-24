import Refine.MoulinMajorityFull.Proof.JoinPlanWireHold
import Refine.MoulinMajorityFull.Proof.StartOpenTests
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg Refine.MoulinMajorityFull.Wired
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)
theorem Wired.still_openRest (s : Wires G) (j parts t keys) : Wired.Still k X ch
    (LinkAt s.links.length fun l => l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0) (openRest k s j parts t keys) := by
  unfold openRest
  refine still_bind (still_down _) fun c => still_bind (still_down _) fun said => ?_
  split
  swap
  · exact hold_fail
  refine still_bind (still_down _) fun _ => still_bind (still_mapM fun i => still_bind (still_need _) fun _ =>
    still_bind (still_down _) fun y => by split; exacts [hold_pure trivial, hold_fail]) fun sent => ?_
  dsimp only
  split
  on_goal 1 => refine still_bind (still_down _) fun _ => ?_
  all_goals
    refine still_bind (still_down _) fun _ => still_bind (still_mapM fun _ => still_down _) fun _ => ?_
    refine still_bind (still_modify fun _ h => ?_) fun _ => ?_
    · exact linkAt_add h ⟨rfl, rfl, rfl, rfl⟩
    · refine still_put _ _ fun _ _ => ?_
      exact ⟨rfl, rfl, rfl, rfl⟩
theorem start_link' {s : OnState G} {j data parts t keys} (hT : testsOf X s.1.1 j data = some (parts, t, keys)) (f : Feed) {l}
    (e : (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1.1.links[s.1.1.links.length]? = some l) :
    l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0 := by
  have e0 : wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f =
      (let y := runW k X ch (act k (.start j data)) s.1.1 (s.1.2.2, s.2) f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := rfl
  have e1 : act k (.start j data) = MoulinMajority.startRun k j data := rfl
  have e2 : runW k X ch (MoulinMajority.startRun k j data) s.1.1 (s.1.2.2, s.2) f =
      runW k X ch (openWith s.1.1 j data (openRest k s.1.1 j)) s.1.1 (s.1.2.2, s.2) f := by
    rw [opening_eq, runW_bind]
    rfl
  rw [e0, e1, e2, open_tests, hT] at e
  exact (still_openRest k X ch s.1.1 j parts t keys s.1.1 (s.1.2.2, s.2) f fun _ e => by simp at e).1 l e
end Refine.MoulinMajorityFull
