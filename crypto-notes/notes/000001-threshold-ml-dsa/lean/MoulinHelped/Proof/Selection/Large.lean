import MoulinHelped.Model.Selection
import MoulinHelped.Proof.Packed.Base
noncomputable section
namespace MoulinHelped.Bound
open Classical Finset

def CountSkew : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ →
  #L ≤ G.f ρ → #K + G.minBatch ρ ≤ #(G.members ρ) → min (G.f ρ) (#(G.members ρ) - G.minBatch ρ) / 2 < #K → #(G.members ρ) - G.minBatch ρ < 2 * #K →
  History ρ L K n p → n ≤ min (G.f ρ) (#(G.members ρ) - G.minBatch ρ) / 2 + 1 +
    ((#(G.members ρ) - G.minBatch ρ) - #K + (2 * #K - (#(G.members ρ) - G.minBatch ρ) + 2).choose 2 - 1)

end MoulinHelped.Bound
