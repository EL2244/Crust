import Moulin.Engine.Ring
import Moulin.Proof.Chain.WitSpecRows
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts
open Classical Function Common
open Common (Layer)
open Moulin.Proof.Chain (Inside)

variable {α : Type}
theorem not_inside {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
    {o' : Q' → Bool} (x : Q) (hx : o x) [Infinite (R x)] : ¬ Inside L o o' := fun ⟨_, code, _, _, _, _, _, h, _⟩ =>
  not_injective_infinite_finite _ (h x hx)
end MoulinUnaided.Whole.Parts.Layouts
