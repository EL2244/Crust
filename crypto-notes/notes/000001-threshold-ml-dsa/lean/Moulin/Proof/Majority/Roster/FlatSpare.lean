import MoulinUnaided.Whole.Pairwise.Prf
import MoulinUnaided.Whole.Parts.Shape
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset MoulinUnaided.Box
open MoulinUnaided.Whole.Parts.Shapes (Shape Shaped)
variable {G : Setup}

theorem size_le {ρ : ℕ} {s : Shape} (h : Shaped G ρ s) : s.size ≤ #(G.on ρ) := by
  have := card_image_le (s := G.on ρ) (f := G.point)
  rwa [h.2.2.1, Nat.card_Icc, Nat.add_sub_cancel] at this
end MoulinUnaided.Whole.Marking
