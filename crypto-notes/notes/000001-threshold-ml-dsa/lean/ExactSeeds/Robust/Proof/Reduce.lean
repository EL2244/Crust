import ExactSeeds.Robust.Proof.Rules
import ExactSeeds.Robust.Proof.ReduceOf
import ExactSeeds.Robust.Proof.KeysOf
/-! # The protocol reduces to the online game, to the stock signer and to FIPS 204 as written -/
namespace ExactSeeds.Robust.Proof

theorem reduces : Reduces := reduces_of rules grows
theorem unforgeable : Unforgeable := unforgeable_of reduces
theorem keysUnforgeable : Keys.Unforgeable := keysUnforgeable_of reduces
theorem asWritten : Keys.AsWritten := asWritten_of reduces
theorem atDesign : Keys.AtDesign := atDesign_of reduces
end ExactSeeds.Robust.Proof
