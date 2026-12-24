import Gyre.Late.Proof.KeepDrive
import Gyre.Late.Proof.StepAll
import Gyre.Late.Proof.Hooks
import Gyre.Late.Proof.Ends
import Gyre.Late.Proof.Blank
import Gyre.Late.Proof.Sum
import Gyre.Late.Proof.ChainTop
/-! # The late game: the theorems -/
namespace Gyre.Late.Main

theorem records : Records := records_of keeps routes step_holds hooks ends blanks
theorem settles : Settles := settles_of records (Chain.chained_of keeps)
end Gyre.Late.Main
