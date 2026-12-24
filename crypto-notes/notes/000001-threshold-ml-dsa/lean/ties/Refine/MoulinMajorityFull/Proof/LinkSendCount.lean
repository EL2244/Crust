import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.Stream
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

theorem fields_count (l : Link G) (h : l.fields ≠ []) : l.n + 1 - l.start ≤ 2 ^ 16 := by
  unfold Link.fields at h
  split_ifs at h with ht
  · have hn : l.n < l.task.rounds.length := by
      by_contra c
      exact h (List.getD_eq_default _ _ (by omega))
    have hl : l.task.rounds.length ≤ 28 := by
      rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, checkRounds]
    omega
  · have hn : l.n - l.start < (onlineRounds l.task l.attempts l.live l.taken).length := by
      by_contra c
      exact h (List.getD_eq_default _ _ (by omega))
    have hl : (onlineRounds l.task l.attempts l.live l.taken).length = 6 := by simp [onlineRounds]
    omega
end Refine.MoulinMajorityFull
