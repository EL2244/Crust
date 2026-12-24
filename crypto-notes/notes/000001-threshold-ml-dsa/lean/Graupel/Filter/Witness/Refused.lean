import Graupel.Filter.Witness.RefusedSpec
/-! # Graupel: the filters refuse two answers -/
namespace Graupel.Filter
open Common Finset

theorem zero_ball : sampleInBall (fun _ => 0) = fun k => if k.val = 0 ∨ 208 ≤ k.val then 1 else 0 := by decide +kernel
theorem full_ball : sampleInBall (fun _ => 255) = 0 := by decide +kernel
theorem refused : Refused := by
  have near : autocorrelation (sampleInBall fun _ => 0) 1 = 46 := by rw [zero_ball]; decide +kernel
  refine ⟨⟨by rw [zero_ball]; decide +kernel, near, fun h => ?_⟩, full_ball, fun h => ?_⟩
  · have := h.2.2.1 1 (by decide); rw [near] at this; exact absurd this (by decide)
  · have := h.2.2.2.2; rw [full_ball] at this; simp at this
end Graupel.Filter
