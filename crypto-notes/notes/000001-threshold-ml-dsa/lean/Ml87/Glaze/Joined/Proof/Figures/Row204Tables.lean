import Ml87.Glaze.Joined.Proof.Figures.Row204Data
/-! # Row 204: the tables, by the kernel -/
namespace Glaze.Game.Joined.Qty.Row204

theorem valid₀ : choice.up.valid = true := by decide +kernel
theorem valid₁ : choice.down.valid = true := by decide +kernel
theorem table₀ : choice.up.coefs 0 21 = t₀ := by decide +kernel
theorem table₁ : choice.up.coefs 21 21 = t₁ := by decide +kernel
theorem table₂ : choice.up.coefs 42 21 = t₂ := by decide +kernel

end Glaze.Game.Joined.Qty.Row204
