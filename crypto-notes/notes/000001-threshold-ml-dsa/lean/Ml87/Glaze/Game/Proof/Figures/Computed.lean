import Ml87.Glaze.Game.Proof.Figures.Sound
import Ml87.Glaze.Game.Proof.Figures.RowA
import Ml87.Glaze.Game.Proof.Figures.RowB
import Ml87.Glaze.Game.Proof.Figures.RowC
import Ml87.Glaze.Game.Proof.Figures.RowD
import Ml87.Glaze.Game.Proof.Figures.RowE
import Ml87.Glaze.Game.Proof.Figures.RowF
import Ml87.Glaze.Game.Proof.Figures.RowG
import Ml87.Glaze.Game.Proof.Figures.RowH
import Ml87.Glaze.Game.Proof.Figures.RowI
import Ml87.Glaze.Game.Proof.Figures.RowJ
import Ml87.Glaze.Game.Proof.Figures.RowK
import Ml87.Glaze.Game.Proof.Figures.RowL
-- A copy of `Glaze.Game.Proof.Figures.Computed` at the constants of ML-DSA-87.
/-! # The computation of the lack and of a wrap -/
namespace Glaze.Game.Qty

/-- The checks leave room under the figure for the lack. -/
theorem computed_room : ∀ ρ ∈ rows, ∃ b t lam s : ℝ, 4101 / 4096 * ρ.B ≤ b ∧ 1 < t ∧ 0 ≤ lam ∧ 0 ≤ s ∧ s ≤ 100 ∧ ∀ h, ρ.fewest ≤ h → h ≤ ρ.m →
    (1 + 2⁻¹ ^ 150) * (lowPart ρ h b t + cutPart ρ h b + highPart ρ h b lam) ≤ 0.2295 / 2 ^ 72 ∧ wrapPart ρ h b s ≤ 2⁻¹ ^ 212 := fun ρ h => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have l : i < 12 := hi
  interval_cases i
  exacts [rowCheck_sound h row0, rowCheck_sound h row1, rowCheck_sound h row2, rowCheck_sound h row3,
    rowCheck_sound h row4, rowCheck_sound h row5, rowCheck_sound h row6, rowCheck_sound h row7,
    rowCheck_sound h row8, rowCheck_sound h row9, rowCheck_sound h row10, rowCheck_sound h row11]
theorem computed : Computed := fun ρ h =>
  let ⟨b, t, lam, s, h1, h2, h3, h4, h5, all⟩ := computed_room ρ h
  ⟨b, t, lam, s, h1, h2, h3, h4, h5, fun k k1 km => ⟨(all k k1 km).1.trans (by norm_num), (all k k1 km).2⟩⟩

end Glaze.Game.Qty
