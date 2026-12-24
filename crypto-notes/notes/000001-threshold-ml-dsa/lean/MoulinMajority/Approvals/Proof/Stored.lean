import MoulinMajority.Approvals.Statement
import MoulinMajority.Proof.Further
import MoulinMajority.Proof.LinkAll
noncomputable section
namespace MoulinMajority.Approvals.Exact
open Classical Shared.Games Moulin.Proof Common
theorem close_mono {G : Setup} {k : Kit G} {α : Type} {last : α → State G → Box.X Bool} {v M A} {x y : ℝ} (h : Close (k := k) last v M A x)
    (u : x ≤ y) : Close (k := k) last v M A y := le_trans h (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl)
theorem storedOnBytes : StoredOnBytes := fun G k ok =>
  have L := linked G k Unit (fun _ s => pure (decide (Further.Apart s))) ok
  ⟨fun A v M a b => close_mono (L.1 A v M a b) (Further.stored G _ ok.1), fun A n M a b => close_mono (L.2.1 A n M a b) (Further.stored G _ ok.1),
    fun A n d h M a b => close_mono (L.2.2 A n d h M a b) (Further.stored G _ ok.1)⟩
end MoulinMajority.Approvals.Exact
