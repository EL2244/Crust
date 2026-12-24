import Pick.Proof.Rule
import Pick.Proof.Nonce
/-! # The ranked pick: the theorems -/
namespace Pick

theorem isLaw' : IsLaw := isLaw
theorem identity' : Identity := identity
theorem fullHeight' : FullHeight := fullHeight
theorem lostHeights' : LostHeights := lostHeights
theorem massIdentity' : MassIdentity := massIdentity
theorem byAll' : ByAll := byAll
theorem overNonce' : OverNonce := overNonce
theorem linearRule' : LinearRule := linearRule
theorem rulePicks' : RulePicks := rulePicks
theorem masks' : Masks := masks
end Pick
