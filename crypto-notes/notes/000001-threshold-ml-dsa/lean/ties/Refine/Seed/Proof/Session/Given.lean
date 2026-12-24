import Refine.Seed.Statement.Session
import Refine.Seed.Proof.Log
import Refine.Seed.Proof.Parse

/-! # Claims of other modules that the session reads -/

namespace Refine.Seed.Session.Proof

theorem log_claim : Log.Claim := Log.Proof.claim
theorem gathering : Gathering := Refine.Seed.Proof.gathering
theorem opening : Opening := Refine.Seed.Proof.opening
theorem spreading : Spreading := Refine.Seed.Proof.spreading
theorem heads : Heads := Refine.Seed.Proof.heads

end Refine.Seed.Session.Proof
