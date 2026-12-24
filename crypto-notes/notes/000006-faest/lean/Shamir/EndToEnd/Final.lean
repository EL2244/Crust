import Shamir.EndToEnd.Main
import Shamir.EndToEnd.HonestComplete
import Shamir.Protocol.Main
import Shamir.Protocol.CompleteMain
/-! The composition with the protocol for larger committees. -/
namespace Faest.Shamir.E2E

theorem unforgeable : Unforgeable := unforgeable_of composes secure
theorem quantumUnforgeable : QuantumUnforgeable := quantumUnforgeable_of quantumComposes secure
theorem Honest.deploymentsComplete : Honest.DeploymentsComplete :=
  have value := valueStep Rep3.Three.checkStep
  Honest.deploymentsComplete_of secure
    (finishes_from value (agreeStep value orderStep extractStep) setupStep (coupleStep offsetStep value orderStep))

end Faest.Shamir.E2E
