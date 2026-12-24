import Refine.Seed.Statement.BatchTop

/-! # BatchTop: Small, by exact arithmetic -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Refine.Seed Refine.Seed.BatchTop

set_option exponentiation.threshold 1000 in
theorem small : Small := by
  unfold Small _root_.Seed.Phase.Real.collide rare calls twins
  have hc : (Fintype.card Dig : ℝ) = 2 ^ 384 := by
    simp [Dig, Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [hc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

end Refine.Seed.BatchTop.Proof
