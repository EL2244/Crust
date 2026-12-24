import Gyre.Records.Late.Proof.KeepDrive
import Gyre.Records.Late.Proof.StepAll
import Gyre.Records.Late.Proof.Hooks
import Gyre.Records.Late.Proof.Ends
import Gyre.Records.Late.Proof.Blank
import Gyre.Records.Late.Proof.Sum
import Gyre.Records.Late.Proof.ChainTop
/-! # The late game with resharing: the theorems -/
namespace Gyre.Records.Late.Main

theorem records : Records := records_of keeps routes step_holds hooks ends blanks
theorem settles : Settles := settles_of records (Chain.chained_of keeps)
end Gyre.Records.Late.Main
