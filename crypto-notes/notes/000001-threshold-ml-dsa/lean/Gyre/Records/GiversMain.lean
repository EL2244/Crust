import Gyre.Records.Proof.GiversWider
import Gyre.Records.Proof.GiversShare
import Gyre.Records.Proof.GiversJoined
import Gyre.Records.Main
import Gyre.Reshare.GiversMain
/-! # Real links with resharing, honest givers agree: the theorems -/
namespace Gyre.Records.Givers.Main
open Gyre.Engine (Suite gyreGood)

theorem allBut : AllBut := Givers.allBut
theorem wider (Γ : Suite) : Wider Γ := Givers.wider Γ
/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem hides {Γ : Suite} (G : Γ.Good) : Hides Γ := Givers.hides G
theorem unforgeable : Unforgeable := unforgeable_of (hides gyreGood) Reshare.Givers.Main.unforgeable
theorem agree {Γ : Suite} (G : Γ.Good) : Agree Γ := Givers.agree Reshare.Main.carries G
theorem trueShare {Γ : Suite} (G : Γ.Good) : TrueShare Γ := Givers.trueShare Reshare.Main.carries G
theorem ofKey : OfKey := Givers.ofKey
theorem joined : Joined Engine.gyre := joined_of (trueShare gyreGood) Records.Main.keeps
end Gyre.Records.Givers.Main
