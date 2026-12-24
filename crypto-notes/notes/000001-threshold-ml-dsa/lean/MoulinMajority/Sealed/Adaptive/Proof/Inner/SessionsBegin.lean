import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsEarly
/-! # The streams that a party fetches -/
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Common
variable {G : Setup}
def fetch (t : Task G) (j : Party G) : Code G (PairStreams × PairStreams) := do pure (← call (Need.stream t j true), ← call (Need.stream t j false))
end MoulinMajority.Adaptive.Sessions
