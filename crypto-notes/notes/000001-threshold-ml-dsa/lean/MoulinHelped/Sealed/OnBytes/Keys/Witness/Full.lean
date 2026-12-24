import MoulinHelped.Sealed.OnBytes.Keys.Witness.FullProof
/-! # The witnesses at full size -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
theorem full : AtFullSize := ⟨Sizes.full, rfl, by rw [Sizes.full_all, Finset.card_univ, Fintype.card_fin]; rfl, rfl, rfl, by decide +kernel, rfl, Sizes.full_fits, Sizes.full_runs, Sizes.full_terms⟩
theorem pairs_agree : PairsAgree := fun _ => Sizes.pair_agrees
end MoulinHelped.Sealed.OnBytes.Keys.Making
