import Glaze.Centred.Game.Proof.Figures.Sound
import Glaze.Centred.Game.Proof.Figures.RowsA
import Glaze.Centred.Game.Proof.Figures.RowsB
import Glaze.Centred.Game.Proof.Figures.RowsC
import Glaze.Centred.Game.Proof.Figures.RowsD
import Glaze.Centred.Game.Proof.Figures.RowsE
import Glaze.Centred.Game.Proof.Figures.RowsF
import Glaze.Centred.Game.Proof.Figures.RowsG
import Glaze.Centred.Game.Proof.Figures.RowsH
import Glaze.Centred.Game.Proof.Figures.RowsI
-- A copy of `Glaze.Game.Proof.Figures.Computed` for lists of rows, files and three widths.
/-! # The computation of the lack and of a wrap -/
namespace Glaze.Game.Qty

theorem Computed.mono {ρ : Row} {W W' : ℝ} (h : Computed ρ W) (l : W ≤ W') : Computed ρ W' :=
  let ⟨b, t, lam, s, h1, h2, h3, h4, h5, all⟩ := h
  ⟨b, t, lam, s, h1, h2, h3, h4, h5, fun k k1 km => ⟨(all k k1 km).1.trans (by gcongr), (all k k1 km).2⟩⟩
theorem computed_table {ρ : Row} (h : ρ ∈ table) : Computed ρ (room ρ) := by
  have sound {n a E sizes} (s : Sizes a sizes) (m : Meets n a E sizes) (e : ρ.number = n) : Computed ρ (room ρ) :=
    rowCheck_sound (List.mem_append_left _ h) (rowCheck_of s (m ρ h e))
  have n := (by decide +kernel : ∀ ρ ∈ table, 1 ≤ ρ.number ∧ ρ.number ≤ 115 ∧ (ρ.number ≤ 21 ∨ 101 ≤ ρ.number)) ρ h
  generalize e : ρ.number = k at n
  obtain ⟨n1, n2, n3 | n3⟩ := n <;> interval_cases k
  exacts [sound sized852 row1 e, sound sized818 row2 e, sound sized788 row3 e, sound sized760 row4 e, sound sized733 row5 e, sound sized672 row6 e,
    sound sized628 row7 e, sound sized628 row8 e, sound sized628 row9 e, sound sized570 row10 e, sound sized628 row11 e, sound sized570 row12 e,
    sound sized570 row13 e, sound sized523 row14 e, sound sized523 row15 e, sound sized523 row16 e, sound sized760 row17 e,
    sound sized672 row18 e, sound sized570 row19 e, sound sized570 row20 e, sound sized523 row21 e, sound sized852 row101 e,
    sound sized818 row102 e, sound sized788 row103 e, sound sized760 row104 e, sound sized733 row105 e, sound sized672 row106 e,
    sound sized628 row107 e, sound sized570 row108 e, sound sized628 row109 e, sound sized570 row110 e, sound sized523 row111 e,
    sound sized760 row112 e, sound sized672 row113 e, sound sized570 row114 e, sound sized523 row115 e]
/-- The checks read no variance, so they hold for the rows of key generation too. -/
theorem computed_room {ρ : Row} (h : ρ ∈ rows) : Computed ρ (room ρ) := by
  rcases List.mem_append.1 h with h | h
  · exact computed_table h
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h
    exact computed_table (ρ := σ) (List.mem_filter.1 hσ).1
/-- The checks leave room under the figure for the lack. -/
theorem computed (ρ : Row) (h : ρ ∈ rows) : Computed ρ 0.2735 := (computed_room h).mono (by rw [room]; split_ifs <;> norm_num)
theorem computed_centred (ρ : Row) (h : ρ ∈ rows) (c : ρ.Centred) : Computed ρ 0.24 := (computed_room h).mono (by rw [room, if_neg c]; norm_num)

end Glaze.Game.Qty
