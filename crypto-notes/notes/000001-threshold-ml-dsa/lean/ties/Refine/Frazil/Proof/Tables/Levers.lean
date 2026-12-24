import Refine.Frazil.Proof.Tables.Adders
import Refine.Frazil.Proof.Tables
import Refine.Frazil.Proof.Tables.Levers.Laws
import Refine.Frazil.Proof.Tables.Levers.Signs
import Refine.Frazil.Proof.Tables.Levers.Values
/-! # Shared coins, adders and the deeper tables -/
noncomputable section
namespace Refine.Frazil.Tables.Proof

theorem leverValues_holds : LeverValues := leverValues_of leverScripts_holds
theorem deeperLaws_holds : DeeperLaws := deeper_laws
theorem signs_holds : Signs := signs_hold

end Refine.Frazil.Tables.Proof
