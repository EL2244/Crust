import Pingo.Programs.Proof

/-! # Pingo: the theorems on forgery under the integer programs -/
namespace Pingo
theorem programsDrawn : ProgramsDrawn := Game.programsDrawn
theorem fixedToKeyOnly : FixedToKeyOnly := Game.Programs.fixedToKeyOnly
theorem fixedSized : FixedSized := Game.Programs.fixedSized
theorem fixedWhole : FixedWhole := Game.Programs.fixedWhole
theorem fixedRamp : FixedRamp := Game.Programs.fixedRamp
theorem fixedStock : FixedStock := Game.Programs.fixedStock
namespace Programs
theorem calls : Calls := Proof.calls
theorem solverCallsFixed : SolverCallsFixed := fun Γ κ C h some A N k n row c =>
  have z := calls Γ C h some _ N.relayed (2 ^ 18) k n row (relayCounts Γ κ C A N c)
  ⟨Game.counted fun o key => (z o key).1, Game.counted fun o key => (z o key).2⟩
theorem honestDraws : HonestDraws := Proof.honestDraws
theorem signs : Signs := Proof.signs
theorem whole' : Whole := Proof.whole'
theorem onRamp : OnRamp := Proof.onRamp
theorem ratedRamp : RatedRamp := Proof.ratedRamp
theorem onStock : OnStock := Proof.onStock
theorem onStockAny : OnStockAny := Proof.onStockAny
theorem onCover : OnCover := Proof.onCover
end Programs
end Pingo
