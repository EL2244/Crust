import Refine.MoulinSealed.Statement
import Refine.MoulinSealed.Proof.Apart
import Refine.MoulinSealed.Proof.Chain
import Refine.MoulinSealed.Proof.Inner
import Refine.MoulinSealed.Proof.InnerKeys
import Refine.MoulinSealed.Proof.Join
import Refine.MoulinSealed.Proof.Labels
import Refine.MoulinSealed.Proof.Off
import Refine.MoulinSealed.Proof.Rest
import Refine.MoulinSealed.Proof.Seat
import Refine.MoulinSealed.Proof.Span
import Refine.MoulinSealed.Proof.Start
import Refine.MoulinSealed.Proof.Whole
namespace Refine.MoulinSealed

/-- The translated layer meets its claims. -/
theorem refines : Claim := fun hw _ => ⟨fun R => ⟨fun i keys hedge =>
    have L := layer_claim hw; have B {P} (I : moulin_majority.prepare.Program P) := batch_claim L I
    ⟨L, start_claim hw L, seats_claim, fun _ I => ⟨B I, inner_claim hw (B I)⟩, ⟨keying_claim L, inner_keys_claim hw L⟩,
      fun _ => model_claim R i keys hedge, fun _ _ D l I => join_claim D l L (B I) (inner_claim hw (B I))⟩,
    passes_through hw, chain_claim R hw, rest_claim R hw, apart R, labels_claim R⟩,
  fun W => ⟨span_apart W, fun i keys hedge _ D l => span_claim W i keys hedge D l⟩⟩
end Refine.MoulinSealed
