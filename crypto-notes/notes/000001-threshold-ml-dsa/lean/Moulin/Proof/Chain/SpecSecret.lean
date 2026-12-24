import Moulin.Model.Reduction
namespace Moulin.Proof.Chain
open Shared.Games Common Moulin.Proof.Box
def Silent : Prop := ∀ C κ (B : Caller), (∀ i, Leaves (·.forgery = none) (B i)) →
  Shared.Gauss.selfTarget ((toSis C).run ((toCore C).run ((toOne C κ).run B))) = 0
end Moulin.Proof.Chain
