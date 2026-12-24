import Gyre.Keyed.Proof.Top
import Gyre.Keyed.Proof.Split
import Gyre.Keyed.Proof.Conceal
import Gyre.Keyed.Proof.ScrubTop
import Gyre.Keyed.Proof.RedrawTop
import Gyre.Keyed.Proof.RelabelTop
import Gyre.Keyed.Proof.FollowAll
import Gyre.Engine.Main
/-! # Gyre's engine on real links, in the form of the code: the theorems -/
namespace Gyre.Keyed.Main
open Gyre.Engine

theorem provides : Provides := Keyed.provides
/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem hides {Γ : Suite} (G : Γ.Good) : Hides Γ :=
  hides_of (splits Γ) (conceals Γ) (Shape.scrubs Γ) (Shape.redraws Γ) (mimics_of (Shape.relabels Γ) (follows G))
theorem unforgeable : Keyed.Unforgeable := Keyed.unforgeable_of (hides gyreGood) Engine.Main.unforgeable
end Gyre.Keyed.Main
