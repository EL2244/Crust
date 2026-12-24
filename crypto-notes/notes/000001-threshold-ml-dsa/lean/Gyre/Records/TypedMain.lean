import Gyre.Records.Proof.TypedAll
import Gyre.Records.Proof.TypedRequests
import Gyre.Records.Main
/-! # Gyre's party with typed inputs, many records and resharing: the theorems -/
namespace Gyre.Records.Typed.Main
open Gyre.Engine (Suite gyreGood)

/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem reads {Γ : Suite} (G : Γ.Good) : Reads Γ := reads_holds G
theorem unforgeable : Typed.Unforgeable :=
  unforgeable_of Records.Main.provides (reads gyreGood) (Records.Main.hides gyreGood) Reshare.Main.unforgeable
theorem requests (Γ : Suite) : Requests Γ := requests_holds Γ
end Gyre.Records.Typed.Main
