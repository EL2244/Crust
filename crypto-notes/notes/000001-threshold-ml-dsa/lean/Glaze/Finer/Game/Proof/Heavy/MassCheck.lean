import Glaze.Finer.Game.Statement.Heavy
import Glaze.Finer.Game.Proof.Figures.Pieces
-- A copy of `Glaze.Game.Proof.Heavy.MassCheck` for cells of 11 bits and more signers.
/-! # The masses of the proposals, in rationals -/
namespace Glaze.Game.Heavy
open Qty Proof.Table

/-- The exponents in the masses of the first two parts, with `h` honest signers. -/
def lowExp (ρ : Row) (h : ℕ) (t : ℚ) : ℚ := h * ((t ^ 2 - t) * topB ρ ^ 2 / 2 + t * 0.0012) +
  (ρ.T' - h : ℕ) * (t * (0.0037 + topB ρ / 11 - lowB ρ ^ 2 / 2)) - t * (ρ.level / 1000 - 1 / 10 ^ 11)
def highExp (ρ : Row) (h : ℕ) (t : ℚ) : ℚ := h * ((t ^ 2 + t) * topB ρ ^ 2 / 2 + t * 0.0012) +
  (ρ.T' - h : ℕ) * (t * (0.0037 + topB ρ / 11 + topB ρ ^ 2 / 2)) + t * (ρ.level / 1000 + 3.5 - ρ.chain * lnLo)
/-- The check of one row. -/
def massCheck (l : List ℕ) (ρ : Row) : Bool :=
  forceQ (tilt ρ) fun t => forceN ⌈243 * (t * scaleB ρ)⌉.toNat fun a => forceQ (realUp l a) fun m => forceQ (lowUp t) fun low =>
  decide (2 < t ∧ t ≤ 100 ∧ 0 < a ∧ a ≤ 1312 ∧ t * scaleB ρ ≤ a / 243 ∧ 1 ≤ m) && (List.range' ρ.fewest (ρ.m + 1 - ρ.fewest)).all fun h =>
    forceQ (lowExp ρ h t) fun x => forceQ (highExp ρ h t) fun y => decide (x ≤ 4096 ∧ y ≤ 4096 ∧
      low * (expUp x * m ^ (ρ.T' - h)) + 2⁻¹ ^ ρ.chain * (expUp y * m ^ (ρ.T' - h)) + h * 2⁻¹ ^ 77 ≤ 0.99 * 2 ^ 11 * (0.243 / 2 ^ 72))
theorem massChecked₁ : forceL scaled (fun l => (rows.take 2).all (massCheck l)) = true := by decide +kernel
theorem massChecked₂ : forceL scaled (fun l => ((rows.drop 2).take 2).all (massCheck l)) = true := by decide +kernel
theorem massChecked₃ : forceL scaled (fun l => ((rows.drop 2).drop 2).all (massCheck l)) = true := by decide +kernel
theorem massChecked : forceL scaled (fun l => rows.all (massCheck l)) = true := by
  rw [forceL_eq, ← rows.take_append_drop 2, ← (rows.drop 2).take_append_drop 2, List.all_append, List.all_append,
    (forceL_eq ..).symm.trans massChecked₁, (forceL_eq ..).symm.trans massChecked₂, (forceL_eq ..).symm.trans massChecked₃]
  rfl

end Glaze.Game.Heavy
