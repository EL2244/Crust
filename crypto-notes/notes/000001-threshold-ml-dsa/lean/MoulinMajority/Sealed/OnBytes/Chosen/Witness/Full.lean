import MoulinMajority.Sealed.OnBytes.Chosen.Witness.FullProof
/-! # The witnesses at full size -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
theorem full : AtFullSize := ⟨Sizes.full, rfl, by rw [Sizes.full_all, Finset.card_univ, Fintype.card_fin]; rfl, rfl, by decide +kernel, rfl, Sizes.full_fits, Sizes.full_terms⟩
theorem pairs_agree : PairsAgree := fun _ => Sizes.pair_agrees
end MoulinMajority.Sealed.OnBytes.Chosen.Making
