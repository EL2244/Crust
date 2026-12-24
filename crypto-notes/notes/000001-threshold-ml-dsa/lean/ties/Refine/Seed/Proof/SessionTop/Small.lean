import Refine.Seed.Statement.SessionTop
import Refine.Seed.Proof.Session

/-! # SessionTop: Small, by exact arithmetic -/

namespace Refine.Seed.SessionTop.Proof

open Refine.Seed.SessionTop

set_option exponentiation.threshold 1000 in
theorem small : Small := by
  unfold Small _root_.Seed.Session.Real.collide rare calls
  have hc : (Fintype.card Dig : ℝ) = 2 ^ 384 := by
    simp [Dig, Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [hc]
  norm_num

end Refine.Seed.SessionTop.Proof
