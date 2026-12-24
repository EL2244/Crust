import Rime.Proof.Oracle.Lifted.Base
noncomputable section
namespace Shared.Games.Lifted
open Classical Finset Function
open Common
open scoped ENNReal
variable {Q α : Type} {R : Q → Type}

theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  simpa using leaves_bind (f := fun a => pure a) h fun a ha => leaves_pure (i a ha)
end Shared.Games.Lifted
