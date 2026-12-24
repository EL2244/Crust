import MoulinMajority.StandardKem.Proof.Joined
import MoulinMajority.StandardKem.Proof.Figures
import MoulinMajority.StandardKem.Proof.Met
/-! # The theorems on the step to the usual IND-CCA game -/
namespace MoulinMajority.StandardKem.Main
theorem step : Step := stepped
theorem many_to_one : ManyToOne := manyToOne
theorem spread_floor : SpreadFloor := spreadFloor
theorem needs_spread : NeedsSpread := needsSpread
theorem keeps_advantage : KeepsAdvantage := keepsAdvantage
theorem counts_see_no_work : CountsSeeNoWork := countsSeeNoWork
theorem at_circuits : AtCircuits := atCircuits
theorem at_programs : AtPrograms := atPrograms
theorem decapsulations : Decapsulations := StandardKem.decapsulations
theorem figures : Figures := StandardKem.figures
theorem limits : Limits := StandardKem.limits
theorem premises_met : Met := met_all
end MoulinMajority.StandardKem.Main
