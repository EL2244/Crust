import LowerBounds.Nonce.Round.Proof.Bounds
import LowerBounds.Reductions.Main
/-! # Round nonces miss the stock signer's box: the theorems -/
namespace LowerBounds.Nonce.Round.Main
open Common LowerBounds.Reductions
theorem stockMass : StockMass := Round.stockMass_le
theorem gaussianMass : GaussianMass := Round.gaussianMass
theorem radialMass : RadialMass := Round.radialMass
theorem ballShown : BallShown := fun H expandA L _ _ _ P ν n φ δ R C forge o r Q N b κ ε h hR hb hC hκ hε =>
  (Reductions.Main.domination H expandA L _ _ _ P ν n φ δ R C forge (fun k v g z _ => Inside r (o k v g) z) (fun _ => True)
    Q N b κ ε h hR hb hC hκ fun k _ v => by
      rw [chance_eq, mean_bind]
      refine mean_le _ fun g _ => le_trans ?_ (hε (o k v g))
      rw [mean_map, Round.stockMass, chance_eq]
      exact mean_mono _ fun y _ => ind_mono fun ⟨z, _, a, b, _⟩ => ⟨z, a, b⟩).trans_eq
    (by rw [chance_eq, ind_neg (not_not_intro trivial), mean_const, zero_add])
theorem roundNonce : RoundNonce := Round.roundNonce
end LowerBounds.Nonce.Round.Main
