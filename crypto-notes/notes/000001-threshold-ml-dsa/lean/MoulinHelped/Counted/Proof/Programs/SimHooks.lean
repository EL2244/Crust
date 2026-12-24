import MoulinHelped.Counted.Proof.Programs.SimBefore
import MoulinHelped.Counted.Proof.Programs.SimFirst
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}
theorem before_made (k : Kit G) : Made (2 ^ 22) fun c => ∀ E β π [Lends E G k β π] δ φ n, n < 2 ^ 299 → ∀ (a : OnlineRun G) x s wa wx ws,
    lateRun β a wa → step x wx → state β n s ws → _root_.Cost.Ex E δ (boxPort β φ) (tuple [wa, wx, ws]) (Sim.before a x s)
      (fun s' w => state β n s' w ∧ Kin s s') c (beforeFee π φ.move) := before_proved k
theorem first_made (k : Kit G) : Made (2 ^ 25 + 2 ^ 24) fun c => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] φ n, n < 2 ^ 299 → ∀ (z : World G) a κ wz wa wκ,
    world β true n z wz → earlyRun β a wa → passedBy β a κ wκ → _root_.Cost.Ex E δ (boxPort β φ) (tuple [wz, wa, wκ]) (Sim.firstCommit z a κ)
      (atSeats a.transcript.task keep) c (firstFee π φ.move a.transcript.task) := first_proved k
end MoulinHelped.Counted.Programs.Simulator
