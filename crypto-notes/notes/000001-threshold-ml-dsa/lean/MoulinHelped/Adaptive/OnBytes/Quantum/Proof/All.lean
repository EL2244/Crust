import MoulinHelped.Adaptive.OnBytes.Proof.RingFair
import MoulinHelped.Adaptive.OnBytes.Proof.SharpFairAll
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Boxed
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Early
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Figure
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.LiftedAll
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Loose
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Names
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Real
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Shape
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Top
import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Unused
/-! # All steps of the quantum form -/
namespace MoulinHelped.Adaptive.OnBytes.Superposed
theorem ringedQ : RingedQ :=
  ringedQ_of (lifted_of upperShape) boxed realBox_le (unused_of namesRare) tangles looseRing early Linking.wireFair Linking.safeFair
end MoulinHelped.Adaptive.OnBytes.Superposed
