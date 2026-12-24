import RobustTables.Proof.Rate.JoinAll
import RobustTables.Proof.Rate.Ledger

/-! # How often tested positions pass -/
namespace RobustTables
open Rate

theorem testedPass : TestedPass := testedPass_of master rateOk worths tidies ledgers beneath
theorem testedPassDrawn : TestedPassDrawn := testedPassDrawn_of testedPass tidies
theorem stockLeft : StockLeft := stockLeft_of tidies
theorem listedAttempts : ListedAttempts := listedAttempts_of master rateOk worths tidies ledgers beneath
theorem listedSigned : ListedSigned := listedSigned_of master rateOk worths tidies ledgers beneath
theorem skippedFew : SkippedFew := skippedFew_of tidies
theorem fewBlank : FewBlank := fewBlank_of master blankOk tidies ledgers beneath

end RobustTables
