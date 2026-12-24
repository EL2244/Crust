import Refine.Nunatak.Proof.Whole.All
import Nunatak.Engine.Proof.Labels.WireTop
/-! # The cost of the engine under KMAC -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire

theorem costAtKmac : CostKmac := by
  intro h C e e' c strong A m d o fw makes
  obtain ⟨-, -, n₃⟩ := counts c C.O.mac A m d o makes
  have y := @Nunatak.Engine.Labels.wireLabelled EarlyRule.specified world gfField etaMac _ (crateCode h) e e'
    Nunatak.Engine.Labels.kmac strong c (toWire c C.O.mac A) (3 * d) (fun x => (n₃ x).2.2.2.2.1)
  unfold cost costUnderKmac
  rw [fw]
  dsimp only at y ⊢
  push_cast at y
  linarith
theorem secureKmac : SecureKmac := fun W h C e e' c A m d o L fw short makes hL =>
  let s := secure W h C c A m d o L short makes hL
  ⟨s.1.trans (add_le_add_right (costAtKmac h C e e' c false A m d o fw makes) _),
    s.2.trans (add_le_add_right (costAtKmac h C e e' c true A m d o fw makes) _)⟩

end Refine.Nunatak.Whole
