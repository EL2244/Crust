import MoulinMajority.Witness.Controls.RunShowLockPlan
import MoulinMajority.Witness.Controls.RunShowWalkStart
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem kOf_skip (j : Party G3) : kOf (memberC false true true) j = fun r l => skipLock (kOf own j r l) := by
  obtain ⟨k, hk⟩ := memberC_first true true true (Task.plan t3) t3 j
  have h2 : memberC false true true (Task.plan t3) t3 j = .send {} (fun r l => skipLock (k r l)) := by
    rw [← memberC_skip true true (Task.plan t3) t3 j rfl rfl, hk, skipLock_fly (by simp)]
  unfold kOf
  dsimp only
  rw [h2, show own (Task.plan t3) t3 j = .send {} k from hk]

theorem w3_skip : w3 (memberC false true true) = skipW (w3 own) := by
  simp only [w3, skipW, List.map_cons, List.map_nil, kOf_skip]
  rfl
end MoulinMajority.Ablation.Game
