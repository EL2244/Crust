import Ml87.Glaze.Centred.Game.Proof.Figures.Pieces
-- A copy of `Glaze.Centred.Game.Proof.Heavy.MassCheck` at the constants of ML-DSA-87.
/-! # The masses of the proposals, in rationals -/
namespace Glaze.Game.Heavy
open Qty Proof.Table

/-- The exponents in the masses of the first two parts, with `h` honest signers. -/
def lowExp (ρ : Row) (h : ℕ) (t : ℚ) : ℚ := h * ((t ^ 2 - t) * topB ρ ^ 2 / 2 + t * 0.0012) +
  (ρ.T' - h : ℕ) * (t * (0.0037 + topB ρ / 11 - lowB ρ ^ 2 / 2)) - t * (ρ.level / 1000 - 1 / 10 ^ 11)
def highExp (ρ : Row) (h : ℕ) (t : ℚ) : ℚ := h * ((t ^ 2 + t) * topB ρ ^ 2 / 2 + t * 0.0012) +
  (ρ.T' - h : ℕ) * (t * (0.0037 + topB ρ / 11 + topB ρ ^ 2 / 2)) + t * (ρ.level / 1000 + 3.5 - ρ.chain * lnLo)
/-- The check of one row at the tilt `t`. -/
def massCheck (l : List ℕ) (ρ : Row) (t : ℕ) : Bool :=
  forceQ t fun t => forceN ⌈243 * (t * scaleB ρ)⌉.toNat fun a => forceQ (realUp l a) fun m => forceQ (lowUp t) fun low =>
  decide (2 < t ∧ t ≤ 100 ∧ 0 < a ∧ a ≤ 1312 ∧ t * scaleB ρ ≤ a / 243 ∧ 1 ≤ m) && (List.range' ρ.fewest (ρ.m + 1 - ρ.fewest)).all fun h =>
    forceQ (lowExp ρ h t) fun x => forceQ (highExp ρ h t) fun y => decide (x ≤ 4096 ∧ y ≤ 4096 ∧
      low * (expUp x * m ^ (ρ.T' - h)) + 2⁻¹ ^ ρ.chain * (expUp y * m ^ (ρ.T' - h)) + h * 2⁻¹ ^ 77 ≤ 0.99 * 2 ^ 11 * (0.23 / 2 ^ 72))
/-- The check on a list of rows. -/
def massChecks (s : List Row) : Bool := forceL scaled fun l => s.all fun ρ => massCheck l ρ (100000 * ρ.level / ((ρ.T' + 1) * ρ.bt ^ 2))
theorem massChecks_cut (n : ℕ) {s : List Row} (a : massChecks (s.take n) = true) (b : massChecks (s.drop n) = true) : massChecks s = true := by
  rw [massChecks, forceL_eq] at a b ⊢
  rw [← s.take_append_drop n, List.all_append, a, b, Bool.and_self]
theorem massLow₁ : massChecks ((table.take 12).take 4) = true := by decide +kernel
theorem massMid₁ : massChecks (((table.take 12).drop 4).take 4) = true := by decide +kernel
theorem massHigh₁ : massChecks (((table.take 12).drop 4).drop 4) = true := by decide +kernel
theorem massChecked₁ : massChecks (table.take 12) = true := massChecks_cut 4 massLow₁ (massChecks_cut 4 massMid₁ massHigh₁)
theorem massLow₂ : massChecks (((table.drop 12).take 12).take 4) = true := by decide +kernel
theorem massMid₂ : massChecks ((((table.drop 12).take 12).drop 4).take 4) = true := by decide +kernel
theorem massHigh₂ : massChecks ((((table.drop 12).take 12).drop 4).drop 4) = true := by decide +kernel
theorem massChecked₂ : massChecks ((table.drop 12).take 12) = true := massChecks_cut 4 massLow₂ (massChecks_cut 4 massMid₂ massHigh₂)
theorem massLow₃ : massChecks (((table.drop 12).drop 12).take 4) = true := by decide +kernel
theorem massMid₃ : massChecks ((((table.drop 12).drop 12).drop 4).take 4) = true := by decide +kernel
theorem massHigh₃ : massChecks ((((table.drop 12).drop 12).drop 4).drop 4) = true := by decide +kernel
theorem massChecked₃ : massChecks ((table.drop 12).drop 12) = true := massChecks_cut 4 massLow₃ (massChecks_cut 4 massMid₃ massHigh₃)
theorem massChecked {ρ : Row} (h : ρ ∈ rows) : massCheck scaled ρ (100000 * ρ.level / ((ρ.T' + 1) * ρ.bt ^ 2)) = true := by
  have one {σ : Row} (h : σ ∈ table) : massCheck scaled σ (100000 * σ.level / ((σ.T' + 1) * σ.bt ^ 2)) = true := by
    rw [← table.take_append_drop 12, ← (table.drop 12).take_append_drop 12, List.mem_append, List.mem_append] at h
    rcases h with h | h | h
    exacts [List.all_eq_true.1 ((forceL_eq ..).symm.trans massChecked₁) σ h, List.all_eq_true.1 ((forceL_eq ..).symm.trans massChecked₂) σ h,
      List.all_eq_true.1 ((forceL_eq ..).symm.trans massChecked₃) σ h]
  rcases List.mem_append.1 h with h | h
  · exact one h
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h
    exact one (σ := σ) (List.mem_filter.1 hσ).1

end Glaze.Game.Heavy
