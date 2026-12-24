import GyreHelped.Engine.Statement.Circuit
import GyreHelped.Proof.AheadLaw
/-! # The law of a draw

A draw is the index of the hidden values in the box of `maskKey`, which `GyreHelped.Ahead.hidEmb` maps to the values
themselves; so a uniform draw has their law. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Common

theorem hid_eq_hidEmb : Draw.hid = Ahead.hidEmb := rfl

/-- **Draws.** -/
theorem draws : Draws := by
  rw [Draws, hid_eq_hidEmb, ← Ahead.hidLaw_eq]
end GyreHelped.Engine.Circuit
