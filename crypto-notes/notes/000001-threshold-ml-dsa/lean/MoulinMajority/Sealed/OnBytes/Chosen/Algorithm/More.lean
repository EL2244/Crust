import MoulinMajority.Sealed.OnBytes.Chosen.Algorithm.MoreProof
/-! # Three further theorems on the solvers -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
theorem solvers_under_each_code : SolversUnderEachCode := Further.solversEvery
theorem further_inputs_apart : FurtherInputsApart := Further.inputsApart
theorem solvers_send : SolversSend := Further.sending
end MoulinMajority.Sealed.OnBytes.Chosen.Making
