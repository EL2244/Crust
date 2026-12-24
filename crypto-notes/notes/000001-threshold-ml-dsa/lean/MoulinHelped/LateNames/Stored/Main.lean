import MoulinHelped.LateNames.Stored.Proof
/-! # The theorems on stored shares with late names -/
namespace MoulinHelped.LateNames.Stored
theorem stored_consistent : StoredConsistent := storedConsistent
theorem binds : Binds := LateNames.binds
theorem gives_reported : GivesReported := givesReported
end MoulinHelped.LateNames.Stored
