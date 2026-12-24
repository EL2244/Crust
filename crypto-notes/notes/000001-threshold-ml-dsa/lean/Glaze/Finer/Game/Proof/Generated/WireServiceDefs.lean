import Glaze.Finer.Game.Statement.WiredClaims
-- A copy of `Glaze.Game.Proof.Generated.WireServiceDefs` for cells of 11 bits and more signers.
/-! # The mark of one encapsulation among the calls of the service -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ}

/-- Marks the calls for the encapsulation `x`. -/
def isLink (x : Link Γ R₀) : Service π R₀ → Bool | .link y => y = x | _ => false
/-- The client asks for each encapsulation at most once. -/
def Once (B : Client π R₀) : Prop := ∀ keys x, Law.Calls (isLink x) (B keys) 1

end Glaze.Game.Generated.WireService
