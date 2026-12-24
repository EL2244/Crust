import RobustTables.Proof.RequestsBatches

/-! # Robust Frazil, the games above `Parties`: the calls of the forger, counted by requests -/
namespace RobustTables.MainRequestsAbove

attribute [local irreducible] Common.Law.Calls Common.Prog.Calls Firm.ForgerHashes
theorem swornRequests : SwornRequests := RobustTables.swornRequests
theorem runRequests : RunRequests := RobustTables.runRequests
theorem bothRequests : BothRequests := RobustTables.bothRequests
theorem joinedRequests : JoinedRequests := RobustTables.joinedRequests
theorem batchRequests : BatchRequests := RobustTables.batchRequests
theorem chainRequests : ChainRequests := RobustTables.chainRequests
theorem wholeRequests : WholeRequests := RobustTables.wholeRequests
theorem joinedWholeRequests : JoinedWholeRequests := RobustTables.joinedWholeRequests

end RobustTables.MainRequestsAbove
