import Consensus.Forensic.Proof.Safety
/-! The top theorem on forks that name their signers. -/
namespace Consensus.Forensic

theorem forksName : ForksName := safety_forensic

end Consensus.Forensic
