import Quantum.Proof.ReprogramGlue
import Quantum.Proof.ReprogramEmbed
import Quantum.Proof.ReprogramCells
import Quantum.Proof.ReprogramTie
import Quantum.Proof.JointDeg
import Quantum.Proof.JointNorm
import Quantum.Proof.BridgeTop
import Quantum.Proof.BaseTop
import Quantum.Proof.ReprogramCore
import Common.Prog
import Common.Oracle
/-! # ReprogramRule and ReprogramManyRule -/
namespace Quantum
open Reset
theorem Reset.treeOn (X : Type) : TreeOn X := cells (fun C _ D Y α _ _ S T ψ E J q d N hψ hT => by
  obtain ⟨a, b⟩ := tied C D Y α S T ψ E J q d N hψ hT
  rw [b, funext a]; exact core_of Joint.degrees Joint.norms C D Y α S T ψ E J q d N hψ hT) X
theorem Reset.meanRule : MeanRule := (glue bridge bridgeCounts treeOn).1
theorem reprogramManyRule : ReprogramManyRule := (glue bridge bridgeCounts treeOn).2
theorem reprogramRule : ReprogramRule := embed meanRule
end Quantum
