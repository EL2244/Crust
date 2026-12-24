import Refine.Seed.Proof.Bridge.Bytes
import Refine.Seed.Proof.Bridge.Formed
import Refine.Seed.Proof.Bridge.Held
import Refine.Seed.Proof.Bridge.Join

/-! # Votes and openings on a session's table -/

namespace Refine.Seed.Bridge.Proof

theorem claim : Claim :=
  ⟨ends, fun {_} => ⟨from_bytes, reads, votes, true_holds⟩, fields, shown, events, meets, true_formed, held, bounds⟩

end Refine.Seed.Bridge.Proof
