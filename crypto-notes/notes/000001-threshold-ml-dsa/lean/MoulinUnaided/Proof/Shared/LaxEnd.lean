import MoulinUnaided.Proof.Shared.EndRows
import MoulinUnaided.Proof.Shared.EndSum
import MoulinUnaided.Proof.Shared.LaxPlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Lax

theorem plants : Plants := fun _ _ _ ν H ρ 𝒜 U event _ => End.plants_at ν H ρ 𝒜 U event
theorem draws : Draws := fun _ _ _ ν H ρ 𝒜 U event _ => End.draws_at ν H ρ 𝒜 U event
theorem ends : Ends := fun _ _ _ ν H ρ 𝒜 U event _ => End.ends_at ν H ρ 𝒜 U event
theorem whole (h1 : Plants) (h2 : Stops) (h3 : Draws) (h4 : Splits) (h5 : Isolates) (h6 : Covers) (h7 : Forms)
    (h8 : Tails) (h9 : Hops) (h10 : Redraws) (h11 : Ends) : Whole := fun G F α ν H ρ 𝒜 U event hs =>
  End.whole_at (h1 G F α ν H ρ 𝒜 U event hs) (h2 G F α ν H ρ 𝒜 U event hs) (h3 G F α ν H ρ 𝒜 U event hs)
    (h4 G F α ν H ρ 𝒜 U event hs) (h5 G F α ν H ρ 𝒜 U event hs) h6 h7 h8 (h9 G F α ν H ρ 𝒜 U event hs)
    (h10 G F α ν H ρ 𝒜 U event hs) (h11 G F α ν H ρ 𝒜 U event hs)
end MoulinUnaided.Engine.Shared.Lax
