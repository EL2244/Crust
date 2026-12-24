import Refine.Frazil.Proof.Honest.Bodies.Three
import Refine.Frazil.Proof.Honest.Bodies.Two
/-! # Bodies -/
namespace Refine.Frazil.Honest
open Refine.Frazil.Proof

theorem bodies_holds : Bodies :=
  ⟨fun _ _ _ _ _ => ⟨under_under .., under_under ..⟩, fun aes _ _ _ _ _ _ h =>
    ⟨fun three m w y rid i index slot told b x H => three_holds h three aes m w y rid i index slot told b x H,
      fun two G i v labels steps V K Δ terms => two_holds h two G i v labels steps V K Δ terms,
      fun μ M s₁ e c => response_holds h μ M s₁ e c⟩⟩

end Refine.Frazil.Honest
