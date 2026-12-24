import Flurry.Witness.Signs
import Flurry.Witness.Live
import Flurry.Witness.Leak
import Flurry.Witness.Threshold
import Flurry.Witness.Fair
/-! # The witnesses and controls, gathered -/
open Common
namespace Flurry.Wit
theorem witnesses : Sums ∧ Joins ∧ Signs ∧ Lives ∧ Same ∧ Controls := ⟨sums, joins, signs, lives, same, controls⟩
theorem setupWitnesses : StringsExist ∧ StockBounded ∧ SetupLives := ⟨stringsExist, stockBounded, setupLives⟩
theorem honestRuns : Honest ∧ SetupSigns := ⟨honestSigns, setupSigns⟩
end Flurry.Wit
