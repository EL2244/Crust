import Aggregate.Callers.Proof
import Aggregate.Callers.Proof.Built
/-! The theorems on the rules for callers. The claims stand in `Aggregate.Callers.Statement` and the file below it. -/
namespace Aggregate.Callers
theorem parses {K : Type} (X : Texts K) : Parses X := Proof.parses
theorem unforgeable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ) (X : Texts Γ.PK) :
    Unforgeable F U X := Proof.unforgeable
theorem recorded {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} (U : ℕ) (X : Texts Γ.PK)
    (Y : Reading F) : Recorded U X Y := Proof.recorded Y
theorem onFlat (X : Texts Common.Bytes) : OnFlat X := Proof.onFlat X
theorem onDigest (X : Texts Common.Bytes) : OnDigest X := Proof.onDigest X
theorem onLayers (X : Texts Common.Bytes) : OnLayers X := Proof.onLayers X
end Aggregate.Callers
