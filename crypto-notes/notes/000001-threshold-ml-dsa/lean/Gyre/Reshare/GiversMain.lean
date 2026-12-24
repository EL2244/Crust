import Gyre.Reshare.Proof.Givers
import Gyre.Reshare.Main
/-! # Honest givers agree: the theorems -/
namespace Gyre.Reshare.Givers.Main
open Gyre.Engine (Suite)

/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem agree {Γ : Suite} (G : Γ.Good) : Agree Γ := Givers.agree G
theorem wider (Γ : Suite) : Wider Γ := Givers.wider Γ
theorem realizes : Realizes := realizes_of Reshare.Main.carries
theorem unforgeable : Unforgeable := unforgeable_of realizes
end Gyre.Reshare.Givers.Main
