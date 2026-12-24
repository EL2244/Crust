import Refine.MoulinHelped.Hashes.Proof.Digests
namespace Refine.MoulinHelped
open Refine.Helped

/-- The outside calls that a table covers, the oracles that the model reads from them, and the collisions behind Clash. -/
theorem hashes : Hashes.Claim :=
  ⟨tabled, covered, serves, MoulinMajority.Calls.premises, oracles_read, digest_is_code, digest_binds, clash_collides, rfl, rfl⟩
end Refine.MoulinHelped
