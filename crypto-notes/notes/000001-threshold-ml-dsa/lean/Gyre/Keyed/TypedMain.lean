import Gyre.Keyed.Proof.TypedAll
import Gyre.Keyed.Main
/-! # Gyre's party with typed inputs: the theorems -/
namespace Gyre.Keyed.Typed.Main
open Gyre.Engine

/-- For any signing circuit with the properties of `Suite.Good`. -/
theorem reads {Γ : Suite} (G : Γ.Good) : Reads Γ := reads_holds G
theorem unforgeable : Typed.Unforgeable :=
  unforgeable_of Keyed.Main.provides (reads gyreGood) (Keyed.Main.hides gyreGood) Engine.Main.unforgeable
end Gyre.Keyed.Typed.Main
