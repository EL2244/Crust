import Ml87.Glaze.Centred.Game.Proof.Figures.Sound
import Ml87.Glaze.Centred.Game.Proof.Figures.RowsA
import Ml87.Glaze.Centred.Game.Proof.Figures.RowsB
import Ml87.Glaze.Centred.Game.Proof.Figures.RowsC
-- A copy of `Glaze.Centred.Game.Proof.Figures.Computed` at the constants of ML-DSA-87.
/-! # The computation of the lack and of a wrap -/
namespace Glaze.Game.Qty

theorem Computed.mono {ρ : Row} {W W' : ℝ} (h : Computed ρ W) (l : W ≤ W') : Computed ρ W' :=
  let ⟨b, t, lam, s, h1, h2, h3, h4, h5, all⟩ := h
  ⟨b, t, lam, s, h1, h2, h3, h4, h5, fun k k1 km => ⟨(all k k1 km).1.trans (by gcongr), (all k k1 km).2⟩⟩
theorem computed_table {ρ : Row} (h : ρ ∈ table) : Computed ρ (room ρ) := by
  have sound {n a E sizes} (s : Sizes a sizes) (m : Meets n a E sizes) (e : ρ.number = n) : Computed ρ (room ρ) :=
    rowCheck_sound (List.mem_append_left _ h) (rowCheck_of s (m ρ h e))
  have n := (by decide +kernel : ∀ ρ ∈ table, 22 ≤ ρ.number ∧ ρ.number ≤ 122 ∧ (ρ.number ≤ 28 ∨ 116 ≤ ρ.number)) ρ h
  generalize e : ρ.number = k at n
  obtain ⟨n1, n2, n3 | n3⟩ := n <;> interval_cases k
  exacts [sound sized636 row22 e, sound sized565 row23 e, sound sized565 row24 e, sound sized636 row25 e, sound sized565 row26 e,
    sound sized475 row27 e, sound sized565 row28 e, sound sized636 row116 e, sound sized565 row117 e, sound sized636 row118 e,
    sound sized565 row119 e, sound sized565 row120 e, sound sized475 row121 e, sound sized565 row122 e]
/-- The checks read no variance, so they hold for the rows of key generation too. -/
theorem computed_room {ρ : Row} (h : ρ ∈ rows) : Computed ρ (room ρ) := by
  rcases List.mem_append.1 h with h | h
  · exact computed_table h
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h
    exact computed_table (ρ := σ) (List.mem_filter.1 hσ).1
/-- The checks leave room under the figure for the lack. -/
theorem computed (ρ : Row) (h : ρ ∈ rows) : Computed ρ 0.2295 := (computed_room h).mono (by rw [room]; norm_num)

end Glaze.Game.Qty
