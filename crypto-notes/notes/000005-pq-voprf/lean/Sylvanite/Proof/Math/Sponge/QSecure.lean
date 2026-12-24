import Sylvanite.Spec.Sponge.QClaims
import Sylvanite.Proof.Math.Sponge.Lazy
import Sylvanite.Proof.Math.Final.LazySuites
import Sylvanite.Proof.Math.Quantum.QLeak
/-! The hash function of the quantum model with one permutation is the sponge over it. -/
open ENNReal
namespace Sylvanite.Sponge
open Final Quantum
variable {M R C Leak : Type} (Z : Sponge M R C) [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
  [DecidableEq R] [DecidableEq C] [DecidableEq M] (W : Reg (PermQ (R × C)))

theorem qunder_fixed (π) : (Z.qunder W π).Fixed (Z.hash π) := fun _ _ => rfl

end Sylvanite.Sponge
