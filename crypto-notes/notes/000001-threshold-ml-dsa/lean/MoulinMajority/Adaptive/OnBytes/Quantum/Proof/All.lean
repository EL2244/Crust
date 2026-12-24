import MoulinMajority.Adaptive.OnBytes.Proof.RingFair
import MoulinMajority.Adaptive.OnBytes.Proof.SharpFairAll
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Boxed
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Early
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Figure
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.LiftedAll
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Loose
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Names
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Real
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Shape
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Top
import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Unused
/-! # All steps of the quantum form -/
namespace MoulinMajority.Adaptive.OnBytes.Superposed
theorem ringedQ : RingedQ :=
  ringedQ_of (lifted_of upperShape) boxed realBox_le (unused_of namesRare) tangles looseRing early Linking.wireFair Linking.safeFair
end MoulinMajority.Adaptive.OnBytes.Superposed
