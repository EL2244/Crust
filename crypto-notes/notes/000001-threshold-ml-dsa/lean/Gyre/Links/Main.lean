import Gyre.Links.Proof.Top
import Gyre.Links.Proof.Split
import Gyre.Links.Proof.Conceal
import Gyre.Links.Proof.ScrubTop
import Gyre.Links.Proof.RedrawTop
import Gyre.Links.Proof.RelabelTop
import Gyre.Links.Proof.FollowAll
import Gyre.Engine.Main
/-! # Gyre's engine on real links: the theorems -/
namespace Gyre.Links.Main

theorem provides : Provides := Links.provides
/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem anyCircuit {Γ : Engine.Suite} (G : Γ.Good) : Hides Γ :=
  hides_of splits conceals Shape.scrubs Shape.redraws (mimics_of Shape.relabels (follows G))
theorem hides : Hides Engine.gyre := anyCircuit Engine.gyreGood
theorem unforgeable : Unforgeable := unforgeable_of hides Engine.Main.unforgeable
end Gyre.Links.Main
