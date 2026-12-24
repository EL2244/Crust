import Glaze.Finer.Game.Rate.Refusing.Main
/-! # Glaze at ML-DSA-65: the rate of a dealer that refuses more than the key check -/
namespace Glaze.Finer
open _root_.Glaze

theorem faultsRare : _root_.Glaze.Game.FaultsRare := _root_.Glaze.Game.faultsRare
theorem rateRefusing : _root_.Glaze.Game.RateRefusing := _root_.Glaze.Game.rateRefusing
theorem keepsExcludes : _root_.Glaze.Game.KeepsExcludes := _root_.Glaze.Game.keepsExcludes
open Game in
theorem Witness.refusing_met : ∀ p ∈ rows.zip rates, ∃ R ≤ (1 + 2⁻¹ ^ 98) * p.2, Setting.Specified
    ⟨p.1, .spec, p.1.dealer.refusing, .spec p.1.T' p.1.dev₂, exactly p.1 .spec⟩ (_root_.Glaze.Game.Witness.atCaps R) ∧ (_root_.Glaze.Game.Witness.atCaps R).total ≤ 2 ^ 180 :=
  _root_.Glaze.Game.Witness.refusing_met

end Glaze.Finer
