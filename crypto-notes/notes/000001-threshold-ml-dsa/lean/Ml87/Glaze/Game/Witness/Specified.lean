import Ml87.Glaze.Game.Statement.Whole
import Ml87.Glaze.Game.Figures.Main
import Ml87.Glaze.Game.Rate.Main
-- A copy of `Glaze.Game.Witness.Specified` at the constants of ML-DSA-87.
/-! # The premises of the joined claim are met at the printed figures -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open JointTest

/-- The caps of the proof, `2¹²⁸` oracle calls, `2⁸⁰` other moves, and no mass left out. -/
def atCaps (R : ℝ) : Numbers := ⟨R, 1 + 0.23 / 2 ^ 72, 2⁻¹ ^ 212, 2⁻¹ ^ 169, 2⁻¹ ^ 185, 5975, 2 ^ 72, 2 ^ 64, 2 ^ 16 - 2, 2 ^ 128, 2 ^ 80, 0⟩
theorem one_le_rate {ρ : Row} {Δ : Dealer ρ} {r : ℝ} (sound : Δ.Sound r) : 1 ≤ r := by
  have e := sound.rate
  generalize hx : ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal = x at e
  have le : x ≤ 1 := by
    rw [← hx]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)
  have ge : 0 ≤ x := hx ▸ ENNReal.toReal_nonneg
  by_contra c
  have r0 : 0 < r := by by_contra d; nlinarith [not_lt.1 d]
  nlinarith [not_le.1 c]
/-- The named dealer for all sizes of a key is sound with `R` at most 1.1. -/
theorem family_sound {ρ : Row} (h : ρ ∈ rows) (L) : ∃ r ≤ 1.1, (ρ.familyDealer L).Sound r := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hi' : i < keyRates.length := hi
  obtain ⟨r, hr, sound⟩ := rateFamily (rows[i], keyRates[i]) (List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hi'⟩, List.getElem_zip⟩) L
  have : ∀ x ∈ keyRates, x ≤ 1.1 := by simp only [keyRates, List.forall_mem_cons]; norm_num
  exact ⟨r, hr.trans (this _ (List.getElem_mem _)), sound⟩
/-- On each row, the printed rotation and rules, the named dealer for all sizes of the key with its bound on `R`, and the exact heavy draw meet all premises of the
bound in print at these counts. -/
theorem specified_met : ∀ p ∈ rows.zip keyRates, ∃ R ≤ p.2, let Δ := p.1.familyDealer; Setting.Specified
    ⟨p.1, .spec, Δ, Δ.steering, fun t => exactly (Δ.row t) .spec⟩ (atCaps R) ∧ (atCaps R).total ≤ 2 ^ 180 := by
  intro p hp
  have h := (List.of_mem_zip hp).1
  have on := familySizes.2.1 _ h fun _ => True
  obtain ⟨r, hr, sound⟩ := rateFamily p hp fun _ => True
  exact ⟨r, hr, ⟨h, on, specNearHaar, sound, fun t => specCovered _ (on t), ⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl, le_rfl,
    by norm_num [atCaps, Numbers.extracted, Numbers.realized], by norm_num [atCaps, Numbers.extracted, Numbers.realized],
    by norm_num [atCaps, Numbers.extracted, Numbers.realized, Numbers.calls], one_le_rate sound⟩, by norm_num [atCaps, Numbers.total]⟩

end Glaze.Game.Witness
