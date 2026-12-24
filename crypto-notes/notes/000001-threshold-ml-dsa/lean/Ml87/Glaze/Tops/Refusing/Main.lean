import Ml87.Glaze.Game.Rate.Refusing.Main
/-! # Glaze at ML-DSA-87: the rate of a dealer that refuses more than the key check -/
namespace Ml87.Glaze
open _root_.Glaze

theorem faultsRare : Game.FaultsRare := Game.faultsRare
theorem rateRefusing : Game.RateRefusing := Game.rateRefusing
theorem keepsExcludes : Game.KeepsExcludes := Game.keepsExcludes
open Game in
theorem Witness.refusing_met : ∀ p ∈ rows.zip keyRates, ∃ R ≤ (1 + 2⁻¹ ^ 98) * p.2, let Δ := p.1.familyDealer.refusing; Setting.Specified
    ⟨p.1, .spec, Δ, Δ.steering, fun t => exactly (Δ.row t) .spec⟩ (Game.Witness.atCaps R) ∧ (Game.Witness.atCaps R).total ≤ 2 ^ 180 :=
  Game.Witness.refusing_met

end Ml87.Glaze
