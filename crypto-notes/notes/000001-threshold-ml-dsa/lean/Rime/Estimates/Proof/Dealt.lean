import Rime.Model.Protocol
/-! # Suites 7 and 11: input and output of the game after key generation

The game itself is in Rime.Estimates.Repair.Proof.Dealt. -/
noncomputable section
namespace Rime.Estimates
open Classical Finset Function Shared.Games Common
variable {G : Setting}
namespace Dealt
/-- The caller gets ρ, the matrix and one verification key for each party, made from its session seed. -/
abbrev Input (G : Setting) := Key × Mat × (Party G → G.W.identity.VK)
/-- A context, a message and two signatures as bytes. -/
abbrev Output := Bytes × Bytes × Bytes × Bytes
end Dealt
end Rime.Estimates
