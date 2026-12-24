import Ml87.Pingo.Statement.Rows
import Ml87.Pingo.Proof.Base.Coin.Window
import Ml87.Pingo.Proof.Base.Coin.Rows
import Ml87.Pingo.Proof.Base.Relation.Wrap
/-! # The numbers of the rows -/
noncomputable section
namespace Ml87.Pingo.Proof
open _root_.Pingo Common Coin

theorem check_rows : ∀ x ∈ rows, Coin.Proof.Check x.1 := by decide +kernel
theorem sized_rows : ∀ x ∈ rows, (1 ≤ x.1.f ∧ x.1.T = 2 * x.1.f + 1 ∧ x.1.T ≤ x.1.N ∧ x.1.T ≤ 17) ∧
    (x.1.f + 1 ≤ x.1.active ∧ x.1.active ≤ x.1.T) ∧ (240 ≤ x.1.B4 ∧ x.1.B4 ≤ 1020) ∧
    (1 ≤ x.1.nE ∧ x.1.nE ≤ 21 ∧ 256 * x.1.nE ≤ x.1.far ∧ x.1.far / 256 < 32) ∧ (9 ≤ x.2 ∧ x.2 ≤ 11) ∧
    (2 * (32 * 941 ^ 2) ≤ (variances x.1 x.2).1 ∧ 2 * 941 ^ 2 ≤ (variances x.1 x.2).2) ∧
    100 ^ 2 * (variances x.1 x.2).1 ≤ 621 ^ 2 * (variances x.1 x.2).2 := by decide +kernel
theorem rowValues : RowValues := ⟨rfl, fun x hx =>
  let ⟨a, b, c, d, e, f, g⟩ := sized_rows x hx
  ⟨Coin.Proof.values_of_check (check_rows x hx), a, b, c, d, e, f, g⟩⟩

variable {r : Row} {b : ℕ}
theorem sized (h : (r, b) ∈ rows) : Sized r b := (rowValues.2 _ h).2
theorem tuned (h : (r, b) ∈ rows) : Relation.Tuned r := by
  obtain ⟨v, s⟩ := rowValues.2 _ h
  refine ⟨s.corrupt.2.2.2.trans (by norm_num), ?_, v.half, v.theta, v.extra⟩
  have h1 : (r.Bt : ℝ) ≤ varpi * r.B := by
    have := Int.floor_le (varpi * r.B)
    rwa [← v.Bt, Int.cast_natCast] at this
  have h2 : r.B ≤ 0.17 := by
    have : (r.B4 : ℝ) ≤ 1020 := by exact_mod_cast s.deviation.2
    rw [Row.B]; linarith
  rw [Relation.dev, div_le_iff₀ Relation.varpi_pos]
  nlinarith [Relation.varpi_pos]

theorem apart_rows : ∀ x ∈ rows, x.1.v1 + 2696 ≤ x.1.far ∧ x.1.far + 255 + 2697 ≤ x.1.v0 + 8192 ∧ x.1.far + 256 ≤ 8192 ∧
    256 * x.1.nE + 2696 ≤ 8192 + x.1.v0 ∧ x.1.v1 + 2696 ≤ 8192 := by decide +kernel
theorem apart (h : (r, b) ∈ rows) : Coin.Proof.Apart r :=
  let ⟨a, b, c, d, e⟩ := apart_rows _ h
  ⟨a, b, c, d, e⟩
theorem rowWindow : RowWindow := fun x hx => by
  obtain ⟨h1, h2, -⟩ := apart_rows x hx
  have a := Real.log_two_gt_d9
  have h1' : (x.1.v1 : ℝ) + 2696 ≤ x.1.far := by exact_mod_cast h1
  have h2' : (x.1.far : ℝ) + 255 + 2697 ≤ x.1.v0 + 8192 := by exact_mod_cast h2
  have d : 7.3 ≤ 2697 * delta := by unfold delta; linarith
  exact ⟨Coin.Proof.window_of (apart (b := x.2) hx), d.trans (mul_le_mul_of_nonneg_right (by linarith) Coin.Proof.delta_pos.le),
    d.trans (mul_le_mul_of_nonneg_right (by linarith) Coin.Proof.delta_pos.le)⟩

end Ml87.Pingo.Proof
