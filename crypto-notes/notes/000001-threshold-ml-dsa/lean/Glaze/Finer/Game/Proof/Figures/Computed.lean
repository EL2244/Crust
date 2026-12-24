import Glaze.Finer.Game.Proof.Figures.Sound
import Glaze.Finer.Game.Proof.Figures.RowA
import Glaze.Finer.Game.Proof.Figures.RowB
import Glaze.Finer.Game.Proof.Figures.RowC
import Glaze.Finer.Game.Proof.Figures.RowD
import Glaze.Finer.Game.Proof.Figures.RowE
import Glaze.Finer.Game.Proof.Figures.RowF
import Glaze.Finer.Game.Proof.Figures.RowG
-- A copy of `Glaze.Game.Proof.Figures.Computed` for cells of 11 bits and more signers.
/-! # The computation of the lack and of a wrap -/
namespace Glaze.Game.Qty

/-- The checks leave room under the figure for the lack. -/
theorem computed_room : ∀ ρ ∈ rows, ∃ b t lam s : ℝ, 4101 / 4096 * ρ.B ≤ b ∧ 1 < t ∧ 0 ≤ lam ∧ 0 ≤ s ∧ s ≤ 100 ∧ ∀ h, ρ.fewest ≤ h → h ≤ ρ.m →
    (1 + 2⁻¹ ^ 150) * (lowPart ρ h b t + cutPart ρ h b + highPart ρ h b lam) ≤ 0.2425 / 2 ^ 72 ∧ wrapPart ρ h b s ≤ 2⁻¹ ^ 212 := fun ρ h => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have l : i < 7 := hi
  interval_cases i
  exacts [rowCheck_sound h row0, rowCheck_sound h row1, rowCheck_sound h row2, rowCheck_sound h row3,
    rowCheck_sound h row4, rowCheck_sound h row5, rowCheck_sound h row6]
theorem computed : Computed := fun ρ h =>
  let ⟨b, t, lam, s, h1, h2, h3, h4, h5, all⟩ := computed_room ρ h
  ⟨b, t, lam, s, h1, h2, h3, h4, h5, fun k k1 km => ⟨(all k k1 km).1.trans (by norm_num), (all k k1 km).2⟩⟩

end Glaze.Game.Qty
