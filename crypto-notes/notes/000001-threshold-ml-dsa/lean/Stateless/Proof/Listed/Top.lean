import Stateless.Proof.Listed.Late
import Stateless.Proof.Listed.Detach
import Stateless.Proof.Listed.Mask
import Stateless.Proof.Listed.End
import Stateless.Proof.Listed.DeferIdeal
import Stateless.Proof.Listed.DeferFresh
import Stateless.Proof.Listed.DeferFlat
/-! # Theorem 1 on the listed values

The chain of the plan: the late phase, late attempts made ideal, the detach phase, every attempt on a piece of its own, the
mask phase, and the end in the strong stock game. -/
noncomputable section
namespace Stateless.Listed

/-- **Theorem 1 on the listed values**, given the three steps at which a lacking nonce piece is drawn afresh given its
rounding. -/
theorem unique_of_defer (hc : MeetsCore) (hI : IdealEq) (hD : DetachFlat) (hF : FreshEq) : Unique :=
  unique_of_phases latePhase hI (detachPhase_of hD) hF (maskPhase_of hc) endPhase

/-- **Theorem 1 on the listed values**, from the claims about one attempt: the early part of a view hides the nonce
(`Hides`), and the attempt meets the four properties of the generic core (`MeetsCore`). -/
theorem unique_of (hh : Hides) (hc : MeetsCore) : Unique :=
  unique_of_defer hc (idealEq_of hh hc) (detachFlat_of hh) freshEq
end Stateless.Listed
