import MoulinMajority.WithoutKeyFile.StandardKem.Proof.Joined
import MoulinMajority.WithoutKeyFile.StandardKem.Proof.Figures
import MoulinMajority.WithoutKeyFile.StandardKem.Proof.Met
/-! # The theorems on the step to the usual IND-CCA game -/
namespace MoulinMajority.WithoutKeyFile.StandardKem.Main
theorem at_circuits : AtCircuits := atCircuits
theorem at_programs : AtPrograms := atPrograms
theorem decapsulations : Decapsulations := StandardKem.decapsulations
theorem figures : Figures := StandardKem.figures
theorem limits : Limits := StandardKem.limits
theorem premises_met : Met := met_all
end MoulinMajority.WithoutKeyFile.StandardKem.Main
