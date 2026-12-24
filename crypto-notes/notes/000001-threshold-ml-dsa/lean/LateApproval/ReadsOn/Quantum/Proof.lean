import LateApproval.ReadsOn.Quantum.Statement
import LateApproval.Proof.Keys
import MoulinCores.ReadsOn.Quantum.Proof
noncomputable section
namespace LateApproval.ReadsOn.Quantum
open Common Common.Hop _root_.ReadsOn Keys MoulinCores.ReadsOn.Quantum
open _root_.ReadsOn.Parts (quantum_of)
open MoulinTables.Keys (short_start)

theorem step : Step := fun s ν A _ _ b n => under_key (oneHost s) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (game_whole ν s A) (MoulinTables.Keys.Short s ·.2) (short_start s) (by omega)
  (fun k x t i => whole_kept k 1 s x t i) b n
theorem numbers_of (u : QuantumNumbers) : Numbers := fun s ν F q d h m W a a₁ c n a₂ a₃ a₄ a₅ =>
  quantum_of (step s ν (F.shadow ()) _ m ((meets _ _ _ _ Sum.isLeft).2 F q d h c) n).2 (u s ν F q d h m W a a₁ c n a₂ a₃ a₄ a₅)
end LateApproval.ReadsOn.Quantum
