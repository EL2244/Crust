import MoulinMajority.LateNames.Stored.Proof
/-! # The theorems on stored shares with late names -/
namespace MoulinMajority.LateNames.Stored
theorem stored_consistent : StoredConsistent := storedConsistent
theorem binds : Binds := LateNames.binds
theorem gives_reported : GivesReported := givesReported
end MoulinMajority.LateNames.Stored
