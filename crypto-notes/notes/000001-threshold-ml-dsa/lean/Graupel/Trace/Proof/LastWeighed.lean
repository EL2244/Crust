import Graupel.Trace.Proof.LastCopy
/-! # The digests of the weights and of the conjugate factors -/
namespace Graupel.Trace.Last
set_option maxRecDepth 100000

theorem weighed : Weighed := by
  simp only [Weighed, x_copy, head_copy, hot_copy, sbar_copy]
  exact ⟨Copy.sums (by decide +kernel), Copy.sums (by decide +kernel), Copy.sums (by decide +kernel),
    Copy.sums (by decide +kernel)⟩
end Graupel.Trace.Last
