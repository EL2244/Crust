import Refine.MoulinMajority.Hashes.Proof.Digests
namespace Refine.MoulinMajority
open Refine.Moulin

/-- The outside calls that a table covers, the oracles that the model reads from them, and the collisions behind Clash. -/
theorem hashes : Hashes.Claim :=
  ⟨tabled, covered, serves, MoulinMajority.Calls.premises, oracles_read, digest_is_code, digest_binds, clash_collides⟩
end Refine.MoulinMajority
