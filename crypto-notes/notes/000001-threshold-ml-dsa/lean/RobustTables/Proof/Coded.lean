import RobustTables.Proof.Coded.Tests
import RobustTables.Proof.Coded.Steps
import RobustTables.Proof.Coded.Tidy
import RobustTables.Proof.Coded.Rules
import RobustTables.Proof.Coded.Talks
import RobustTables.Proof.Coded.Keys
import RobustTables.Proof.Coded.Inputs
import RobustTables.Proof.Coded.Replies
import RobustTables.Proof.Coded.HonestRow
import RobustTables.Proof.Coded.Stated
import RobustTables.Proof.Coded.Points
import RobustTables.Proof.Coded.Tools
import RobustTables.Proof.Coded.Counts
import RobustTables.Proof.Coded.Signs
import RobustTables.Proof.Coded.GameRest
import RobustTables.Proof.Coded.GameAnswer
import RobustTables.Proof.Coded.GameProve
import RobustTables.Proof.Coded.SimRest
import RobustTables.Proof.Coded.SimAnswer
import RobustTables.Proof.Coded.SimProve
import RobustTables.Proof.Coded.RunGame
import RobustTables.Proof.Coded.RunNames
import RobustTables.Proof.Coded.RunSim
import RobustTables.Proof.Coded.Join
import RobustTables.Proof.Sworn

/-! # Accounts on finite data: the claims -/
namespace RobustTables
open Coded Coded.Sworn

theorem codedInputs : CodedInputs := codedInputs_of codedForms
namespace Coded.Sworn
theorem talks : Talks := talks_of codedTests codedSteps
theorem stated : Stated := stated_of codedHonest codedForms
theorem points : Points := points_of codedSteps
theorem gameSame : GameSame := gameSame_of eager follows kept_holds (gameProve_of talks stated) (gameAnswer_of codedTests points) gameRest
theorem gameNames : GameNames := gameNames_of renamesBeside codedInputs
theorem simSame : SimSame :=
  simSame_of eager renames follows codedInputs (simProve_of yieldsRight talks codedTests stated) (simAnswer_of codedTests points) simRest
end Coded.Sworn
theorem codedGame : CodedGame := codedGame_of gameSame gameNames decodedCalls
theorem codedSimulator : CodedSimulator := codedSimulator_of simSame sameCalls decodedCalls bareOnly RobustTables.Sworn.counts
theorem codedStep : CodedStep := codedStep_of RobustTables.Sworn.logs gameSame gameNames simSame decodedCalls forgerSigns
theorem codedLattices : CodedLattices :=
  codedLattices_of codedStep codedSimulator (toLattices_of (reduces_of aheadStep afterStep noiseStep lowerStep bareStep))

end RobustTables
