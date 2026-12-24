import LateApproval.Proof.Fine

/-! # Frazil after a late approval: the calls of the forger by signing moves -/
namespace LateApproval.MainFine

theorem fineCalls : Three.FineCalls := Three.fineCalls
theorem fineOnMessages : Three.Wire.FineCalls := Three.Wire.fineCalls
theorem fineOnEngine : Three.Run.FineCalls := Three.Run.fineCalls
theorem fineCallsTwo : Two.FineCalls := Two.fineCalls
theorem fineOnMessagesTwo : Two.Wire.FineCalls := Two.Wire.fineCalls
theorem fineKeyed : FineKeyed := LateApproval.fineKeyed

end LateApproval.MainFine
