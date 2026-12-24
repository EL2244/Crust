import Nilas.Statement.LateSide
import Nilas.Proof.Side
import Nilas.Proof.CountSplits
/-! # Approval at Answer at the vote keys -/
namespace Nilas.Count
theorem sideBound : SideBound := fun P S W eS μ n q qS U w 𝒜 fit hA hq => by
  have h := bound P (sideScheme S) W eS μ n q qS U w 0 𝒜 fit (sideBounded S) hA hq
  have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.range n) => sideEuf S (Leak.toEuf P (sideScheme S) n p 𝒜)
  linarith
end Nilas.Count
namespace Nilas.Sent
theorem sideBound : SideBound := fun P S W eS μ n q qS U w 𝒜 fit hA hq => by
  have h := bound P (sideScheme S) W eS μ n q qS U w 0 𝒜 fit (sideBounded S) hA hq
  have hs := Finset.sum_le_sum fun p (_ : p ∈ Finset.range n) => sideEuf S (Leak.toEuf P (sideScheme S) n p 𝒜)
  linarith
end Nilas.Sent
