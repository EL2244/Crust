import Rime.Model.FewerAttempts
import Rime.Proof.Figures.Spec
namespace Rime.Constants
theorem HoldsMasked.fewer (h : HoldsMasked) : ∀ ρ ∈ allowed, ∀ a, 2 ≤ a →
    (figMasked ρ a).HoldsMasked ρ (ec - 1) (fR (ofRow ρ) a (ofRow ρ).bmax) :=
  anyK h fun _ _ h a ha => let x := h a ha; ⟨x.1, x.2, x.3, x.4, x.5, x.6⟩
end Rime.Constants
