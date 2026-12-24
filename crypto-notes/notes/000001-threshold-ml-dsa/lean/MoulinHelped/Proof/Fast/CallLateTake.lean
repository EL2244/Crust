import MoulinHelped.Proof.CallWireRun
noncomputable section
namespace MoulinHelped.Fast.CallWire
open Classical Finset Shared.Games MoulinHelped.ByteBlame MoulinHelped.Linking.Keep
variable {G : Setup} {l u : Link G}

def keepersL (l : Link G) : Link G := { l with task := l.task.among l.task.signers }
theorem keepersL_old (b : Road.Batch l.task) {j : Party G} : j ∈ (keepersL l).task.parties ↔ j ∈ l.task.signers := by
  obtain ⟨S', key, K, e⟩ := Road.Batch.form b
  show j ∈ (l.task.among l.task.signers).parties ↔ _
  rw [e]; rfl
theorem keepersL_number (b : Road.Batch l.task) : (keepersL l).task.number = l.task.number := by
  obtain ⟨S', key, K, e⟩ := Road.Batch.form b
  show (l.task.among l.task.signers).number = _
  rw [e]; rfl
end MoulinHelped.Fast.CallWire
