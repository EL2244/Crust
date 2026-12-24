import MoulinUnaided.Proof.Shared.HopTop
import MoulinUnaided.Proof.Shared.LaxPlan
namespace MoulinUnaided.Engine.Shared.Lax.Hop
theorem hops (hI : Isolates) : Hops := fun G F α ν H ρ 𝒜 U event hS i back =>
  Hop.hops_core 𝒜 i back hS.1 (hI G F α ν H ρ 𝒜 U event hS i back)
end MoulinUnaided.Engine.Shared.Lax.Hop
