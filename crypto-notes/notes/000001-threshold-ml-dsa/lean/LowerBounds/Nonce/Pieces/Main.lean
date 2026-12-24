import LowerBounds.Nonce.Pieces.Proof.Bound
import LowerBounds.Reductions.Proof.Nonce
/-! # Two independent pieces cannot both fill the box: the theorems -/
namespace LowerBounds.Nonce.Pieces.Main
open Common LowerBounds.Reductions
theorem twoParts : TwoParts := Pieces.twoParts
theorem testShown : TestShown := fun H expandA L _ _ _ P ν n φ δ R C forge big t Q N b κ ε h hR hb hC hκ hε =>
  (domination H expandA L _ _ _ P ν n φ δ R C forge (fun k v g z _ => big k v g (modq z + t k v g)) (fun _ => True) Q N b κ ε
    h hR hb hC hκ fun k _ v => by
      rw [chance_eq, mean_bind]
      refine mean_le _ fun g _ => le_trans ?_ (hε k v g)
      rw [mean_map, stockMass, chance_eq]
      exact mean_ind_mono _ fun y _ ⟨z, _, a, b, _⟩ => ⟨z, a, b⟩).trans_eq
    (by rw [chance_eq, ind_neg (not_not_intro trivial), mean_const, zero_add])
theorem twoPieces : TwoPieces := Pieces.twoPieces
theorem rows : Rows := Pieces.rows
end LowerBounds.Nonce.Pieces.Main
