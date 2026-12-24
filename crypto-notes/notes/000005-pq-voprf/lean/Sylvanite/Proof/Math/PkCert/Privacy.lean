import Sylvanite.Spec.Lemmas.Math.PkCert.Privacy
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Privacy.Ideal
/-! The certificate's conclusion in the form that client privacy consumes. -/

namespace Sylvanite.Math.PkCert.KeyCert
variable {C : KeyCert} {P : Params}

theorem Rel.good (hC : C.Fits P) {ψ : ZMod P.q} {hψ : IsPrimitiveRoot ψ (2 * P.N)}
    {K : P.FullKey} {w : WitQ P} (H : C.Rel hψ K w) (hB : w.normSq ≤ C.B2) :
    w.lift.Encrypts K ∧ C.Good w.lift :=
  ⟨(H.sound hC hB).1, (H.sound hC hB).2.good⟩

end Sylvanite.Math.PkCert.KeyCert
