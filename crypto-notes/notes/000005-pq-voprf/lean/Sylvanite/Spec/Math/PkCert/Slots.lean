import Sylvanite.Spec.Lemmas.Math.PkCert.Slots
/-!
# NTT slots

Slot `k` is evaluation at `ψ^(2k+1)`, `ψ` a primitive `2N`-th root of unity in a field.
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {F : Type} [Field F] {N : ℕ} [NeZero N] {ψ : F}
/-- NTT slot `k`. -/
noncomputable def slotEval (hψ : IsPrimitiveRoot ψ (2 * N)) (k : ℕ) : Neg F N →+* F :=
  evalAt (RingHom.id F) (ψ ^ (2 * k + 1)) (slot_pow hψ k)

/-- Value of `a` at the point of NTT output `c`. -/
noncomputable abbrev hat (hψ : IsPrimitiveRoot ψ (2 * N)) (n c : ℕ) : Neg F N →+* F :=
  slotEval hψ (brv n c)

end Sylvanite.Math.PkCert
