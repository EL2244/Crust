import Ml87.Glaze.SmallPool.Proof.Counts
import Ml87.Glaze.SmallPool.Proof.Pool
-- At the constants of ML-DSA-87.
/-! # A served pool has fewer than 2^17 coins -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Classical
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)}

theorem Served.small {t : Moulin.Engine.Task (setup Γ C)} (sv : Served t) (ok : Γ.OnLines) : 4 * (order t).quartets < 2 ^ 17 := by
  have := sv.2
  split_ifs at this
  exacts [(OnEngine.room _ (ok.2 (order t).row) (order t).quartets).2.1 this, room.1 _ (ok.2 (order t).row) _ _ this.2]
/-- A task that is served is a batch. -/
theorem Served.batch {t : Moulin.Engine.Task (setup Γ C)} (sv : Served t) : t.to = none := by
  have : 0 < (order t).quartets := by
    have := sv.2
    split_ifs at this
    exacts [this.1, this.2.1]
  obtain ⟨_ | _ | _⟩ := t <;> first | rfl | exact absurd this (show ¬ 0 < (0 * _ + 3) / 4 by simp)

end Glaze.Game.Joined.OnEngine.Squares
