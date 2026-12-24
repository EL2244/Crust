import Refine.SeedEngineFirm.Proof.Honest.Fit.Words
/-! # The claims of Statement.HonestFit -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem setupsAgree : SetupsAgree := Honest.Fit.setupsAgree
theorem fitKeeps : FitKeeps := Honest.Fit.fitKeeps
theorem keysShared : KeysShared := Honest.Fit.keysShared
theorem wordsCancel : WordsCancel := Honest.Fit.wordsCancel
theorem veilsFit : VeilsFit := Honest.Fit.veilsFit
end Refine.SeedEngineFirm.Proof
