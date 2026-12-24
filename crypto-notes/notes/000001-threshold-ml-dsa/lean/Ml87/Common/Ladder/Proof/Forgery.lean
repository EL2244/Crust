import Ml87.Common.Ladder.Proof.Verify
-- A copy of `Common.Ladder.Proof.Forgery` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A shift keeps the uniform distribution -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {W : World}

/-- A shift keeps the uniform distribution. -/
theorem unif_shift {T : Type} [AddGroup T] [Fintype T] (u : T) : (· - u) <$> unif T = unif T := by
  ext x
  rw [PMF.monad_map_eq_map, PMF.map_apply, tsum_eq_single (x + u) fun y hy => if_neg fun c => hy (by rw [c, sub_add_cancel])]
  simp
end Common.Ladder
