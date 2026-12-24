import Gyre.Records.Proof.Standard
import Gyre.Records.Proof.Split
import Gyre.Records.Proof.Conceal
import Gyre.Records.Proof.ScrubTop
import Gyre.Records.Proof.RedrawTop
import Gyre.Records.Proof.RelabelTop
import Gyre.Records.Proof.Rare
import Gyre.Records.Proof.Count
import Gyre.Records.Proof.FollowAll
import Gyre.Records.Proof.Carry
/-! # Gyre's engine on real links, with many records and resharing: the theorems -/
namespace Gyre.Records.Main
open Gyre.Engine (Suite gyreGood)

theorem provides : Provides := Records.provides
/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem hides {Γ : Suite} (G : Γ.Good) : Hides Γ :=
  hides_of (splits Γ) (conceals Γ) (Shape.scrubs Γ) (Shape.redraws Γ) (mimics_of (Shape.relabels Γ) (rare Γ) (follows G)) (counts Γ)
theorem unforgeable : Unforgeable := unforgeable_of (hides gyreGood) Reshare.Main.unforgeable
theorem asks : Asks := Records.asks
theorem fromHighBits : FromHighBits := fromHighBits_of (hides gyreGood)
theorem toStandard : ToStandard := toStandard_of (hides gyreGood)
theorem keeps : KeepsKey Engine.gyre := keepsKey_of gyreGood Reshare.Main.keeps
end Gyre.Records.Main
