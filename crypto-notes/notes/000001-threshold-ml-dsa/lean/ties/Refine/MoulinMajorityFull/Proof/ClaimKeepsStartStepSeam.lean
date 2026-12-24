import Refine.MoulinMajorityFull.Proof.JoinLinked
import Refine.MoulinMajorityFull.Proof.JoinPlanStartPacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (K : Kem) (d : Duty G)

theorem passed_batch {H : Here G} {S key sz} (h : H.l.task = .batch S key sz) : ∃ S' sz', H.passed.l.task = .batch S' key sz' := by
  unfold Here.passed
  split_ifs
  · exact ⟨S, sz, h⟩
  · rcases sz with ⟨n, _ | c, w⟩ <;> exact ⟨_, _, by show H.l.task.afterCommit = _; rw [h]; rfl⟩

theorem batch_seam_any (S key) (sz : Size) : Seam K poolView d (.batch S key sz) d.share (batchRestK K d key) := by
  refine ⟨(batch_seam K d S key 0).1, _, fun κ H hH => ?_, Seamed.pool_ends⟩
  obtain ⟨S', sz', e⟩ := passed_batch hH
  simp only [batchRestK, withKeep_late, StateT.run_bind, pass_run, pure_bind, StateT.run_get, entered, e]
  simp only [late, lateP_map, StateT.run_bind, LawfulMonad.bind_assoc]
  congr 1; funext p
  rcases p with ⟨_ | _, H'⟩ <;> simp [Seamed.poolEnd]

theorem batch_plan_any (X : Tables) (hG : G.Ok) {r : RunOf G} {l m l' S key} {sz : Size} (ht : (Task.batch S key sz : MoulinMajority.Task G).Ok)
    (hj : r.party ∈ S) (hk : r.kind = 2) (hsl : sz.slots ≠ 0 → r.slots ≠ 0) (hnp : r.passed = false) (hf : r.round = 1) {k}
    (e : next X (Run.prog (startRun K d (batchRestK K d key)) (Here.begin r.party (.batch S key sz) r.parts)) l = .wait m k l') :
    RoundPlanAll X poolView d (.batch S key sz) r k := by
  by_cases z : sz.slots = 0
  · obtain ⟨n, c, w⟩ := sz
    obtain rfl : c = 0 := z
    obtain rfl : w = 0 := (ht.2.2.2.2.2.2.resolve_right fun u => absurd u.1 (by decide)).2
    exact (batch_plan K X d hG ht hj hk hf e).all rfl
  · by_cases w : r.party ∈ (Task.batch S key sz : MoulinMajority.Task G).signers
    exacts [batch_plan_packed K X d hG ht z w hk (hsl z) hnp hf e, batch_plan_helper K X d hG ht z hj w hk hf hnp e]
end Refine.MoulinMajorityFull
