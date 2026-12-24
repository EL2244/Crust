import Refine.SeedEngineFirm.Proof.Honest.Account.Prover
/-! # The claims of Statement.HonestAccount -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem answersFit : AnswersFit := Honest.Account.answersFit
theorem proverFits : ProverFits := Honest.Account.proverFits
end Refine.SeedEngineFirm.Proof
