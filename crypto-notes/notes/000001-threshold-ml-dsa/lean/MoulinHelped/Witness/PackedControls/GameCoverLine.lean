import MoulinHelped.Witness.PackedControls.GameCoverPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Moulin.Proof

theorem three_card : #three = 3 := by decide
theorem point_injOn_three : Set.InjOn Gc.point three := fun a _ b _ h => Fin.ext (by simpa [Gc] using h)
theorem point_le_three (a : Party Gc) : Gc.point a ≤ 128 := by
  have := a.isLt; simp only [Gc] at this ⊢; omega

theorem through_three_curve {f : ℕ} (hf : f ≤ 2) (c : ℕ → Twin) :
    through Gc.point three (fun j => curve f c (Gc.point j)) 0 = c 0 := by
  rw [through_curve point_injOn_three (fun a _ => point_le_three a) (by rw [three_card]; omega) c 0]
  simp [curve, Finset.sum_range_succ']
end MoulinHelped.Packed.Ablation.Game.Cover
