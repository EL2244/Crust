import Graupel.Adaptive.Keygen.AllRounds
import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Top
/-! # Graupel with no dealer under adaptive corruption, all rounds on real messages under keys: the theorems -/
namespace Graupel.Adaptive.Keygen.RoundsUnderKeys
theorem hides : RoundsKeyed.Hides := RoundsKeyed.hides
theorem costs : RoundsKeyed.Costs := RoundsKeyed.costs
theorem unforgeable : RoundsKeyed.Holds Net.plain := RoundsKeyed.holds_of AllRounds.unforgeable
theorem from_standard : RoundsKeyed.FromStandard := RoundsKeyed.fromStandard_of AllRounds.from_standard
theorem figures : RoundsKeyed.Figures := RoundsKeyed.figures
end Graupel.Adaptive.Keygen.RoundsUnderKeys
