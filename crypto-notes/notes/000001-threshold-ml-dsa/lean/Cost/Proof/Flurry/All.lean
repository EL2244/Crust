import Cost.Proof.Flurry.Top
import Cost.Proof.Flurry.Sim
import Cost.Proof.Flurry.Steps
import Cost.Proof.Flurry.Guard
import Cost.Proof.Flurry.RealParts
import Cost.Proof.Flurry.Tail
import Cost.Proof.Flurry.Join
import Cost.Proof.Flurry.Outer
import Cost.Proof.Flurry.Distinguisher
import Cost.Proof.Flurry.Worlds
/-! # The counted claim on Flurry, from all its parts -/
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
theorem unforgeable : Unforgeable := unforgeable_of (fun F _ => stepCode F) (fun F _ => frontCode F true) (fun F _ => certifiedCode F) (fun F _ => kitCode F)
  (fun F _ => simCode Leak.gaussCode Leak.hint_code Leak.gauss_near (guardCode F)) (fun _ _ => simLaws) (fun F _ => tailCode F)
  (fun F _ => Honest.eufProgram (stepCode F) (certifiedCode F) (checksCode F) (kitCode F) (realCode F true) (frontCode F false))
  (fun F _ => Honest.kemProgram (stepCode F) (certifiedCode F) (checksCode F) (kitCode F) (realCode F true) (frontCode F true))
  fun F _ => Honest.msisProgram (stepCode F) (certifiedCode F) (checksCode F) (kitCode F) (realCode F false) (frontCode F true)
end Cost.Flurry
