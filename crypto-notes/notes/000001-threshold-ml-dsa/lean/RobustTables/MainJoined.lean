import RobustTables.MainWhole
import RobustTables.Proof.Joined
import RobustTables.Proof.Joined.Whole
import RobustTables.Proof.Joined.Whole.Wider
import RobustTables.Proof.PassesJoined

/-! # Robust Frazil with joined accounts: the theorems -/
namespace RobustTables.MainJoined
open Whole.Knit

theorem joinedError : JoinedError := RobustTables.joinedError
theorem joinedAlone : JoinedAlone := RobustTables.joinedAlone
theorem joinedDelta : JoinedDelta := RobustTables.joinedDelta
theorem joinedTrue : JoinedTrue := RobustTables.joinedTrue
theorem joinedRounds : JoinedRounds := RobustTables.joinedRounds
theorem joinedSound : JoinedSound := RobustTables.joinedSound
theorem joinedAccounts : JoinedAccounts := RobustTables.joinedAccounts
theorem joinedVerdict : JoinedVerdict := RobustTables.joinedVerdict
theorem joinedRunRows : JoinedRunRows := RobustTables.joinedRunRows
theorem joinedFollows : JoinedFollows := RobustTables.joinedFollows
theorem joinedCleared : JoinedCleared := RobustTables.joinedCleared
theorem joinedAdmitted : JoinedAdmitted := RobustTables.joinedAdmitted
theorem joinedRule : JoinedRule := RobustTables.joinedRule
theorem joinedSim : JoinedSim := RobustTables.joinedSim
theorem joinedStep : JoinedStep := RobustTables.joinedStep
theorem joinedReduces : JoinedReduces := RobustTables.joinedReduces
theorem joinedSigns : JoinedSigns := RobustTables.joinedSigns
theorem joinedNumbers : JoinedNumbers := RobustTables.joinedNumbers
theorem joinedLattices : JoinedLattices := RobustTables.joinedLattices
theorem joinedWider : JoinedWider := Whole.Knit.joinedWider
theorem joinedWholeStep : JoinedWholeStep := Whole.Knit.joinedWholeStep
theorem onJoinedWhole : OnJoinedWhole := Whole.Knit.onJoinedWhole
theorem joinedProgress : JoinedProgress := RobustTables.joinedProgress
theorem joinedFoul : JoinedFoul := RobustTables.joinedFoul
theorem joinedLookedSigns : JoinedLookedSigns := RobustTables.joinedLookedSigns

end RobustTables.MainJoined
