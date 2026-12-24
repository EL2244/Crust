import Refine.MoulinLines.Proof.Transforms
import Refine.MoulinLines.Proof.Mixer
import Refine.MoulinLines.Proof.Layout
import Refine.MoulinLines.Proof.Factors
import Refine.MoulinLines.Proof.Nonce
import Refine.MoulinLines.Proof.Played
import Refine.MoulinLines.Proof.Carry
namespace Refine.MoulinLines

/-- The linear maps, the hashes and the constants of moulin-lines meet their claims. -/
theorem refines : Claim := fun h64 =>
  have on {D M first N} (L : Layout D M first N) (G : Good M first) (hN : N.nonce = MoulinTracked.Lines.Profile.nonce) :
      OnProfile D M first N :=
    have H := nonce L G (factors L G) (mixer h64) hN
    ⟨L, expands L G, factors L G, mixes_of L G (mixer h64), H, played L H, carried G hN⟩
  ⟨on layout18 good18 rfl, on layout35 good35 rfl, transforms, mixer h64, hashes, constants⟩
end Refine.MoulinLines
