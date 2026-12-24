import MoulinMajority.Sealed.OnBytes.ChosenMoves.Algorithm.MoreProof
/-! # Three further theorems on the solvers -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem solvers_under_each_code : SolversUnderEachCode := Further.solversEvery
theorem inputs_apart : InputsApart := Further.inputsApart
theorem solvers_send : SolversSend := Further.sending
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
