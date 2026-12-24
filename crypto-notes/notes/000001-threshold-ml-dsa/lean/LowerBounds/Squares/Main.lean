import LowerBounds.Squares.Proof.ManyClaims
import LowerBounds.Squares.Proof.Normal
import LowerBounds.Squares.Proof.Tower

/-! # The price of a nonce that is hidden by opened squares: the top theorems -/

namespace LowerBounds.Squares

theorem count : CountClaim := count_holds
theorem tower_count : TowerClaim := tower_holds
theorem engine_count : EngineCountClaim := engineCount_holds
theorem leak_of_one_pass : LeakClaim := leak_holds
theorem leak_with_widths : LeakWidthsClaim := leakWidths_holds
theorem squares : SquaresClaim := squares_holds
theorem many : ManyClaim := many_holds
theorem many_with_widths : ManyWidthsClaim := manyWidths_holds
theorem many_by_events : EventsClaim := events_holds
theorem events_with_widths : EventsWidthsClaim := eventsWidths_holds
theorem price : PriceClaim := price_holds
theorem normal_simulator : NormalSimulatorClaim := normalSimulator_holds

end LowerBounds.Squares
