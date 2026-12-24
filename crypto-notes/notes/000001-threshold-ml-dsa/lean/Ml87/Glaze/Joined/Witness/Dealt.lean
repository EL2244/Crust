import Ml87.Glaze.Joined.Statement.Line
-- A copy of `Glaze.Joined.Witness.Dealt` at the constants of ML-DSA-87.
/-! # The rounded rows have the variances of the deal -/
namespace Glaze.Game.Joined.Rounded
open Finset

/-- The variance at which the deal of section 11 of specs/rime-wider.md draws a value of `a w²`: `n` times the multiple of `2⁻¹⁶` nearest to `a w²/n`, with `n = m` for the noise in `u₀` and else `n = 1`. -/
def dealt (w a : ℚ) (n : ℕ) : ℚ := n * ⌊2 ^ 16 * (a / n * w ^ 2) + 1 / 2⌋ / 2 ^ 16
/-- The pieces and noises of a row have the variances of this deal. -/
def AsDealt (ρ : Row) : Prop := ∀ w ∈ [ρ.width.1, ρ.width.2], ρ.piece w = dealt w ρ.α 1 ∧ ∀ G, ∀ a ∈ ρ.noise G, ρ.var G w = dealt w a (if G = ∅ then ρ.m else 1)
theorem asDealt {ρ : Row} (h : ρ.fixed = true) : AsDealt ρ := fun w _ =>
  ⟨by simp [Row.piece, Row.variance, dealt, h, round_eq], fun G a e => by
    rw [Option.mem_def] at e
    simp only [Row.var, e, Option.getD_some]
    by_cases z : G = ∅ <;> simp [Row.variance, dealt, h, round_eq, z, mul_div_assoc]⟩

/-- Each row with `T < N` of the joined and of the centred table stands among the rows of the claims at the variances of the deal, and without the rounding no such row has them. -/
theorem _root_.Ml87.Glaze.Joined.Witness.dealtRows :
    (∀ x ∈ table, x.1 < x.2.1 → ∃ L ∈ lines, L.toSize = x.2.2.1 ∧ L.toExtra = x.2.2.2 ∧ L.T = x.1 ∧ L.N = x.2.1 ∧ AsDealt L.toRow) ∧
    (∀ ρ ∈ Game.table, ρ.T < ρ.N → { ρ with fixed := true } ∈ rows ∧ AsDealt { ρ with fixed := true }) ∧
    (∀ L ∈ lines, L.T < L.N → L.fixed = false → ¬ AsDealt L.toRow) ∧ ∀ ρ ∈ rows, ρ.T < ρ.N → ρ.fixed = false → ¬ AsDealt ρ := by
  refine ⟨fun x hx lt => ?_, fun ρ h lt => ⟨List.mem_append_right _ (List.mem_map.2 ⟨ρ, List.mem_filter.2 ⟨h, by simpa using lt⟩, rfl⟩), asDealt rfl⟩, fun L h lt f d => ?_, fun ρ h lt f d => ?_⟩
  · obtain ⟨L, m, a, b, c, d, e⟩ := (by decide +kernel : ∀ x ∈ table, x.1 < x.2.1 → ∃ L ∈ lines, L.toSize = x.2.2.1 ∧ L.toExtra = x.2.2.2 ∧ L.T = x.1 ∧ L.N = x.2.1 ∧ L.fixed = true) x hx lt
    exact ⟨L, m, a, b, c, d, asDealt e⟩
  · exact (by decide +kernel : ∀ L ∈ lines, L.T < L.N → L.fixed = false → L.piece L.width.2 ≠ dealt L.width.2 L.α 1) L h lt f (d _ (by simp)).1
  · exact (by decide +kernel : ∀ ρ ∈ rows, ρ.T < ρ.N → ρ.fixed = false → ρ.piece ρ.width.2 ≠ dealt ρ.width.2 ρ.α 1) ρ h lt f (d _ (by simp)).1
/-- In units of `2⁻¹⁶`, the variances of a piece and of the noise in `u₀` on the two parts of each rounded line. On each recentred line and row a single rounding of `α₀ w²` gives another variance on some part. -/
theorem _root_.Ml87.Glaze.Joined.Witness.dealtUnits :
    (lines.filter (·.fixed)).map (fun L => (L.number, [L.piece L.width.1, L.piece L.width.2, L.var ∅ L.width.1, L.var ∅ L.width.2].map (2 ^ 16 * ·))) =
      [(201, [329384, 144787, 0, 0]), (202, [666501, 292973, 6553603, 2880759]), (203, [893256, 392648, 6553602, 2880756]), (204, [666501, 292973, 6553603, 2880759]),
      (205, [893256, 392648, 6553602, 2880756]), (221, [437695, 180884, 3211263, 1327104]), (222, [326586, 134966, 3211264, 1327102]), (223, [161398, 66700, 0, 0]), (225, [437695, 180884, 3211263, 1327104])] ∧
    ∀ ρ ∈ lines.map (·.toRow) ++ rows, ρ.fixed = true → ∀ a ∈ ρ.α₀, a = 100 ∧ ∃ w ∈ [ρ.width.1, ρ.width.2], ρ.var ∅ w ≠ dealt w a 1 := by decide +kernel

end Glaze.Game.Joined.Rounded
