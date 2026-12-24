import MoulinMajority.Proof.RealXAboveMarks
noncomputable section
namespace MoulinMajority.ByteMove

theorem rows : SolverCalls := rows_of reducer_steps (safe_steps_of above_steps)

end MoulinMajority.ByteMove
