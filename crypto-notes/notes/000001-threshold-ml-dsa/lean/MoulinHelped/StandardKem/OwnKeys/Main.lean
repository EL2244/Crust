import MoulinHelped.StandardKem.OwnKeys.Proof
/-! # The theorems on a key of ML-KEM for each committee -/
namespace MoulinHelped.StandardKem.OwnKeys.Main
theorem at_circuits : AtCircuits := atCircuits
theorem at_programs : AtPrograms := atPrograms
theorem figures : Figures := OwnKeys.figures
theorem premises_met : Met := met_all
end MoulinHelped.StandardKem.OwnKeys.Main
