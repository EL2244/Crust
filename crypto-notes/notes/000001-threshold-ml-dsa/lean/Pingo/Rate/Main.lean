import Pingo.Rate.Proof.Stock
import Pingo.Game.Contents.Top

/-! # Pingo: the rate of the key check -/
namespace Pingo.Rate
open Game.Written (row_of)

theorem rampRate : RampRate := ramp_rate
theorem rangedRate : RangedRate := ranged_rate
theorem stockRate : StockRate := stock_rate
theorem inBits : InBits := in_bits
theorem rampRated : RampRated := fun ρ h C U some N k n ample ramp hC hU κ A fit cover =>
  figures_of_rate ENNReal.toReal_nonneg (ramp_rate ρ (row_of ample) ramp).1 fun R rate =>
    Game.Contents.rampLooped ρ h _ C U some R N k n ample ramp hC hU rate κ A fit cover
theorem continuousRated : ContinuousRated := fun ρ h C U a some N k n ample ramp hC hU a1 a2 a3 a4 κ A fit cover =>
  figures_of_rate ENNReal.toReal_nonneg (ramp_rate ρ (row_of ample) ramp).1 fun R rate =>
    Game.Contents.continuousLooped ρ h _ C U a some R N k n ample ramp hC hU a1 a2 a3 a4 rate κ A fit cover
theorem stockRated : StockRated := stock_rated Game.Contents.stockLoopedSized
end Pingo.Rate
