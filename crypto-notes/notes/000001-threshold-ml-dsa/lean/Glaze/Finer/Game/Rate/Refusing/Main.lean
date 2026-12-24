import Glaze.Finer.Game.Rate.Proof.Refusing
import Glaze.Finer.Game.Whole.Main
import Glaze.Finer.Game.Witness.Specified
-- A copy of `Glaze.Game.Rate.Refusing.Main` for cells of 11 bits and more signers.
/-! # Glaze: the rate of a dealer that refuses more than the key check -/
namespace Glaze.Game

theorem faultsRare : FaultsRare := Rate.faultsRare
theorem rateRefusing : RateRefusing := Rate.rateRefusing_of Whole.printed
theorem keepsExcludes : KeepsExcludes := Rate.keepsExcludes
/-- On each row, the named dealer with the refusals meets the premises of the bound in print, beside the rotation, rules, heavy draw and counts of
`specified_met`. -/
theorem Witness.refusing_met : ∀ p ∈ rows.zip rates, ∃ R ≤ (1 + 2⁻¹ ^ 98) * p.2, Setting.Specified
    ⟨p.1, .spec, p.1.dealer.refusing, .spec p.1.T' p.1.dev₂, exactly p.1 .spec⟩ (Witness.atCaps R) ∧ (Witness.atCaps R).total ≤ 2 ^ 180 := by
  intro p hp
  have h := (List.of_mem_zip hp).1
  obtain ⟨k, r, sound⟩ := (rateRefusing p hp).1 fun _ => True
  exact ⟨r, ((rateRefusing p hp).2 _ k).1 r sound, ⟨h, specNearHaar, sound, specCovered _ h, ⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl,
    by norm_num [atCaps, Numbers.extracted, Numbers.realized], by norm_num [atCaps, Numbers.extracted, Numbers.realized],
    by norm_num [atCaps, Numbers.extracted, Numbers.realized, Numbers.calls], one_le_rate sound⟩, by norm_num [atCaps, Numbers.total]⟩

end Glaze.Game
