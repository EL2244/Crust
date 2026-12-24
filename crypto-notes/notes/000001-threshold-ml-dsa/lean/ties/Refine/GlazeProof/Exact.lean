import Refine.GlazeProof.Proof.Exact.Honest
/-! # The top of the verdict in the oracles of Glaze's game -/
namespace Refine.Glaze.Argument
theorem exact : Exact := ⟨verdict, cheap, recovers⟩
theorem welcomed : Welcomes := welcomes
end Refine.Glaze.Argument
