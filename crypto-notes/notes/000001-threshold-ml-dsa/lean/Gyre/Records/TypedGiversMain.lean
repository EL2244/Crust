import Gyre.Records.Proof.TypedGiversTop
import Gyre.Records.GiversMain
import Gyre.Records.Main
/-! # Typed inputs with resharing, honest givers agree: the theorems -/
namespace Gyre.Records.Typed.Givers.Main
open Gyre.Engine (Suite gyreGood)

theorem same : Same := Givers.same
theorem wider (Γ : Suite) : Wider Γ := Givers.wider Γ
/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem reads {Γ : Suite} (G : Γ.Good) : Reads Γ := reads_holds G
theorem unforgeable : Unforgeable := unforgeable_of Records.Main.provides (Records.Givers.Main.hides gyreGood) Reshare.Givers.Main.unforgeable
theorem agree : Agree Engine.gyre := fun p π _ _ _ enc enc₀ mat H E 𝒜 Q a F =>
  (flagged_le 𝒜 0 0 False).trans (by simpa using unforgeable p π enc enc₀ mat H E 𝒜 0 0 Q a 6 F le_rfl)
theorem requests (Γ : Suite) : Requests Γ := requests_holds Γ
end Gyre.Records.Typed.Givers.Main
