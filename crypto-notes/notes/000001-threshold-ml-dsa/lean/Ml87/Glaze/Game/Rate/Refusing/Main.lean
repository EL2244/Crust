import Ml87.Glaze.Game.Rate.Proof.Refusing
import Ml87.Glaze.Game.Whole.Main
import Ml87.Glaze.Game.Witness.Specified
-- A copy of `Glaze.Game.Rate.Refusing.Main` at the constants of ML-DSA-87.
/-! # Glaze: the rate of a dealer that refuses more than the key check -/
namespace Glaze.Game

theorem faultsRare : FaultsRare := Rate.faultsRare
theorem rateRefusing : RateRefusing := Rate.rateRefusing_of Whole.printed
theorem keepsExcludes : KeepsExcludes := Rate.keepsExcludes
/-- On each row, the named dealer with the refusals meets the premises of the bound in print, beside the rotation, rules, heavy draw and counts of
`specified_met`. -/
theorem Witness.refusing_met : ∀ p ∈ rows.zip keyRates, ∃ R ≤ (1 + 2⁻¹ ^ 98) * p.2, let Δ := p.1.familyDealer.refusing; Setting.Specified
    ⟨p.1, .spec, Δ, Δ.steering, fun t => exactly (Δ.row t) .spec⟩ (Witness.atCaps R) ∧ (Witness.atCaps R).total ≤ 2 ^ 180 := by
  intro p hp
  have h := (List.of_mem_zip hp).1
  obtain ⟨k, on, r, sound⟩ := (rateRefusing.2 p hp).1 fun _ => True
  exact ⟨r, ((rateRefusing.2 p hp).2 _ k on).1 r sound, ⟨h, on, specNearHaar, sound, fun t => specCovered _ (on t), ⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl,
    by norm_num [atCaps, Numbers.extracted, Numbers.realized], by norm_num [atCaps, Numbers.extracted, Numbers.realized],
    by norm_num [atCaps, Numbers.extracted, Numbers.realized, Numbers.calls], one_le_rate sound⟩, by norm_num [atCaps, Numbers.total]⟩

end Glaze.Game
