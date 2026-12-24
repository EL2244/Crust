import Glaze.Centred.Streams.Statement
import Glaze.Centred.Proof.Dealt.Tools
import Glaze.Centred.Game.Fixed.Main
import Glaze.Centred.Game.Whole.Main
/-! # Theorem N on streams, from its parts -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Joins
open Finset hiding image

attribute [local irreducible] Law.Calls unstreamed unnamed₈ Draws.recast hardness forger realize extracting in
theorem secure_of (h₁ : Fresh) (h₂ : NamesOn) : Secure₈ := by
  intro Γ P N e C n Qr U j A sp e0 e1 meets fair sub cnt cap B
  obtain ⟨a₁, c₁⟩ := h₂ Γ P N C n Qr A cnt
  obtain ⟨a₂, c₂⟩ := h₁ Γ P N C n.unnamed Qr _ fair c₁
  obtain ⟨a₃, c₃⟩ := Fixed.Main.sampled Γ P e C n.unnamed Qr _ sp.row sp.sized sp.dealer e0 e1 meets c₂
  have a₄ := a₃.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg (Whole.printed Γ C _ Qr U j _ sp sub c₃ cap))
  exact ⟨(a₁.trans (add_le_add_left (a₂.trans (add_le_add_left a₄ _)) _)).trans_eq (by rw [add_comm, add_comm (redrawn ..), ← add_assoc]; rfl),
    fun o k => Law.calls_mono ((Whole.unforgeable Γ C _ Qr U j _ sp sub c₃).2 o k) (calls_le sp.caps)⟩

end Glaze.Game.Streams
