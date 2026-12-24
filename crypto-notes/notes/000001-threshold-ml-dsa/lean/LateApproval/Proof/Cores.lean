import LateApproval.Proof.Whole
import LateApproval.Proof.Three
import LateApproval.Proof.Two
import MoulinTables.Main

/-! # The bound for released messages with no gate, in both forms -/
namespace LateApproval

theorem Three.core : Three.Core := Three.core_of stepCore stepSigner MoulinTables.Main.verdict MoulinTables.Main.knownErrors
theorem Two.core : Two.Core := Two.core_of stepCore stepSigner

end LateApproval
