import Refine.Chain.Proof.Accounts
import Refine.Chain.Proof.Pass
import Refine.Chain.Proof.Real
/-! The top theorems on the crate chain-core. -/
namespace Refine.Chain

theorem refines : Claim := ⟨fields, votes, encoding, fun S => ⟨messages S, fun hA =>
  ⟨headers hA, committees hA, lists hA, evidences hA, clients hA⟩⟩⟩
theorem real : Real := real_primitives
theorem carried : Carried := carried_to_code
theorem carriedReal : CarriedReal := carried_real
theorem votesPass : VotesPass := votes_pass
theorem accounts : Accounts := accounts_on_code
theorem noEasier : NoEasier := no_easier

end Refine.Chain
