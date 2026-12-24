import Common.Laws
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (Two Tab avg)

theorem bind_up {γ δ : Type} {μ : PMF γ} {K : γ → PMF γ} {K' : δ → PMF δ} {f : γ → δ} (h : μ = μ.bind K)
    (e : ∀ o, K' (f o) = (K o).map f) : μ.map f = (μ.map f).bind K' := by
  rw [PMF.bind_map]
  exact (congrArg (PMF.map f) h).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun o => (e o).symm)))

end MoulinUnaided.Whole.DigestLayer.Lines.Ends
