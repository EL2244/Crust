import Cost.Proof.Flurry.Early
import Cost.Proof.Flurry.Answer
/-! # Flurry on the machine: all steps -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
theorem stepCode (F : Form) [Fine F] : StepCode F (fun _ => True) (2 ^ 18) := stepCode_of F fun k => early_made F k
end Cost.Flurry
