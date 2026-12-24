import Gyre.Adaptive.Proof.Apart
import Gyre.Adaptive.Proof.Band
import Gyre.Adaptive.Proof.Linear
/-! # Gyre's engine under adaptive corruption: the theorems -/
namespace Gyre.Adaptive.Main
theorem realizes : Realizes := realizes_of carries
theorem unforgeable : Unforgeable := unforgeable_of realizes
theorem linear : Linear Engine.gyre ∧ Linear Gyre.Band.Engine.band := ⟨Adaptive.linear Engine.gyreGood, Adaptive.linear Gyre.Band.Engine.good⟩
theorem apart : Apart Engine.gyre ∧ Apart Gyre.Band.Engine.band := ⟨Adaptive.apart _, Adaptive.apart _⟩
theorem onShares : OnShares Engine.gyre ∧ OnShares Gyre.Band.Engine.band :=
  ⟨Adaptive.onShares Engine.gyreGood, Adaptive.onShares Gyre.Band.Engine.good⟩
theorem bandRealizes : Band.Realizes := Band.realizes
theorem bandUnforgeable : Band.Unforgeable := Band.unforgeable
end Gyre.Adaptive.Main
