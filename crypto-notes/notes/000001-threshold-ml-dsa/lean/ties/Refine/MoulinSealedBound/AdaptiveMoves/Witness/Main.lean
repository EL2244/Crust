import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Won
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Controls
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Signs
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Shown
/-! # Witnesses and controls for the sealed game on the code with key generation, resharing and falls: the theorems -/
namespace Refine.MoulinSealedBound.AdaptiveMoves.Witness
theorem back : Back := back_holds
theorem movesAcrossFalls : MovesAcrossFalls := moves_holds
theorem allTables : AllTables := allTables_holds
theorem roomy : Roomy := roomy_holds
theorem metAll : MetAll := metAll_holds
theorem canBeWon : CanBeWon := canBeWon_holds
theorem canBeWonQuantum : CanBeWonQuantum := canBeWonQuantum_holds
theorem pastBound : PastBound := pastBound_holds
theorem untrusted : Untrusted := untrusted_holds
theorem refuses : Refuses := refuses_holds
theorem spoilt : Spoilt := spoilt_holds
theorem signsAfterMove : SignsAfterMove := signs_holds
theorem kemShown : KemShown := kemShown_holds
end Refine.MoulinSealedBound.AdaptiveMoves.Witness
