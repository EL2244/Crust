import MoulinUnaided.Refused.Solvers.Proof
/-! # The top theorems for the win that commands to reshare do not void -/
namespace MoulinUnaided.Refused.Solvers
theorem joined_solvers : Joined.Quantum.Refused.Solvers := joined_solversBorn
theorem joined_wire_solvers : Joined.QuantumWire.Refused.Solvers := Joined.QuantumWire.Main.solversBorn
theorem active_solvers : Active.Refused.Solvers := active_solversBorn
theorem in_use_solvers : InUse.Refused.Solvers := in_use_solversBorn
theorem written_solvers : Written.Refused.Solvers := written_solversBorn
theorem blind : Blind := blindBorn
end MoulinUnaided.Refused.Solvers
