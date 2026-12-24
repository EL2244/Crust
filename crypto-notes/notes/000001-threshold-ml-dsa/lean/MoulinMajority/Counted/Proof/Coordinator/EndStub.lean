import MoulinMajority.Counted.Proof.Coordinator.EndTop
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} (k : Kit G)

theorem seedNames_runs : Runs k (2 ^ 16) (onLink (G := G) fun β t => _root_.Cost.both (begun β t) (msgs t))
    (fun x => seedNames x.1 x.2.1 x.2.2) (fun _ x => seatsOn x.1.task.committee 128) namesFee := seedNames_done k
theorem seedDithers_runs : Runs k (2 ^ 18) (onLink (G := G) fun _ t => msgs t)
    (fun x => seedDithers x.1 x.2) (fun _ _ => Cheaters.shown) dithersFee := seedDithers_done k
theorem closing_made : Made (2 ^ 27) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ
    (x : Link G × ByteBlame.RoundLog G × (Party G → Option Bytes)) w, onLink (fun β t => _root_.Cost.both (begun β t) (words β t)) β x w →
    _root_.Cost.Ex E δ (wiredPort β φ) w (closing x.1 x.2.1 x.2.2) (found x.1.task.committee) c
                  (closingFee.at β π φ + x.2.1.length * flightFee.pure β π) := closing_done k
end MoulinMajority.Counted.Cheaters.Ending
