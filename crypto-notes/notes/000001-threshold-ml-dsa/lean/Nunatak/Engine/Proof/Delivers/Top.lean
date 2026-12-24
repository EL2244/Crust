import Nunatak.Engine.Proof.Delivers.Often
import Nunatak.Engine.Proof.Delivers.BesideHalf
import Nunatak.Engine.Proof.Facts.All
/-! # The claims of `Statement.Delivers`, `Statement.Beside` and `Statement.Attempts`, proved -/
namespace Nunatak.Engine.Delivery

theorem known : Known :=
  ⟨Facts.sizes, Facts.lanes, Facts.causal, Facts.sameTables, Facts.restrict, Facts.sameCoins, Facts.sameTags,
    Facts.dealerHolds, Facts.signerHolds, Facts.rounds⟩

theorem delivers_holds : Delivers := delivers known
theorem deliversFirst_holds : DeliversFirst := deliversFirst known
theorem deliversInTurn_holds : DeliversInTurn := deliversInTurn known
theorem deliversAndSigns_holds : DeliversAndSigns := deliversAndSigns known
theorem falseBitFailsOrSlips_holds : FalseBitFailsOrSlips := falseBitFailsOrSlips known
theorem zeroDelivers_holds : ZeroDelivers := zeroDelivers known
theorem falseBitTaken_holds : FalseBitTaken := falseBitTaken known
theorem falseBitRefused_holds : FalseBitRefused := falseBitRefused known
theorem besideDelivers_holds : BesideDelivers := besideDelivers known
theorem falseHalfRefused_holds : FalseHalfRefused := falseHalfRefused known
theorem falseCoinRefused_holds : FalseCoinRefused := falseCoinRefused known
theorem falseEndRefused_holds : FalseEndRefused := falseEndRefused known
theorem signingKeeps_holds : SigningKeeps := signingKeeps
theorem sessionSigns_holds : SessionSigns := sessionSigns
theorem sessionKeeps_holds : SessionKeeps := sessionKeeps
theorem batchSigns_holds : BatchSigns := batchSigns known
theorem signsOften_holds : SignsOften := signsOften known
end Nunatak.Engine.Delivery
