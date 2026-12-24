import Gyre.Unfiltered.Proof.Ahead
import Gyre.Unfiltered.Proof.Calls
import Gyre.Unfiltered.Proof.Carry
import Gyre.Unfiltered.Proof.CarryFinish
import Gyre.Unfiltered.Proof.End
import Gyre.Unfiltered.Proof.EndSolve
import Gyre.Unfiltered.Proof.Key
import Gyre.Unfiltered.Proof.Mask
import Gyre.Unfiltered.Proof.Mass
import Gyre.Unfiltered.Proof.Met
import Gyre.Unfiltered.Proof.PrepLaw
import Gyre.Unfiltered.Proof.RingKernel
import Gyre.Unfiltered.Proof.RingShort
import Gyre.Unfiltered.Proof.Slot
import Gyre.Unfiltered.Proof.Top
import Gyre.Unfiltered.Proof.View
import Gyre.Unfiltered.Proof.ViewKey

namespace Gyre.Unfiltered
attribute [local irreducible] SisCalls

theorem unforgeable : Unforgeable :=
  top (entropy kernelMean) (hopAhead (prepareLaw bitLaw slotLaw carry) finishLaw) (hopMet encodings)
    (hopMask uniformView) hopAll (hopKey keyLaw (coupling appScale scaleShort))
    (hopEnd (solves scaleShort) encodings) sisCalls

end Gyre.Unfiltered
