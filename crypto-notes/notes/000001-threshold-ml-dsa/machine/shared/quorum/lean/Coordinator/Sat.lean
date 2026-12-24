import CoordinatorProg.DisputeCoordSits
/-! The program of the coordinator in a dispute against its function. -/
namespace Threshold.Moulin.Out
/-- **The coordinator in a dispute follows DisputeCoord.** -/
theorem sits : ∃ Rep, Sits JCode.disputeCoord Rep := ⟨_, JPf.sits⟩
end Threshold.Moulin.Out
