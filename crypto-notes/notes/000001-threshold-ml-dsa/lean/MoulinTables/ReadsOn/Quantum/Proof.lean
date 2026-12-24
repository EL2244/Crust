import MoulinTables.ReadsOn.Quantum.Statement
import MoulinTables.Proof.Keys.Hosts
import MoulinCores.ReadsOn.Quantum.Proof
noncomputable section
namespace MoulinTables.ReadsOn.Quantum
open Common Common.Hop _root_.ReadsOn Keys MoulinCores.ReadsOn.Quantum
open _root_.ReadsOn.Parts (quantum_of)

theorem step : Step := fun s A _ _ b n => under_key (oneHost s) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (game_whole s A) (MoulinTables.Keys.Short s) (short_start s) (by omega)
  (fun k x t i => whole_kept k 1 s x t i) b n
theorem numbers_of (u : QuantumNumbers) : Numbers := fun s F q d h m W a a₁ c n a₂ a₃ a₄ a₅ =>
  quantum_of (step s (F.shadow ()) _ m ((meets _ _ _ _ Sum.isLeft).2 F q d h c) n).2 (u s F q d h m W a a₁ c n a₂ a₃ a₄ a₅)
end MoulinTables.ReadsOn.Quantum
