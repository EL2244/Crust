import RobustTables.MainJoined
import RobustTables.Proof.Coded

/-! # Robust Frazil with accounts on finite data: the theorems -/
namespace RobustTables.MainCoded

theorem codedTests : CodedTests := RobustTables.codedTests
theorem codedSteps : CodedSteps := RobustTables.codedSteps
theorem codedForms : CodedForms := RobustTables.codedForms
theorem codedKeys : CodedKeys := RobustTables.codedKeys
theorem codedRules : CodedRules := RobustTables.codedRules
theorem codedHonest : CodedHonest := RobustTables.codedHonest
theorem codedInputs : CodedInputs := RobustTables.codedInputs
theorem codedReplies : CodedReplies := RobustTables.codedReplies
theorem codedGame : CodedGame := RobustTables.codedGame
theorem codedSimulator : CodedSimulator := RobustTables.codedSimulator
theorem codedReads : CodedReads := RobustTables.codedReads
theorem codedStep : CodedStep := RobustTables.codedStep
theorem codedSigns : CodedSigns := RobustTables.codedSigns
theorem codedLattices : CodedLattices := RobustTables.codedLattices

end RobustTables.MainCoded
