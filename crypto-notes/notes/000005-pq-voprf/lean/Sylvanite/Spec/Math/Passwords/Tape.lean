import Sylvanite.Spec.Math.Passwords.ToolsDefs
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
/-! Programs that draw their coins from a tape of uniform bytes. -/
namespace Sylvanite.Pw
open Final PMF

/-- The next `n` bytes of a tape, with zeros after its end. -/
def next (n : ℕ) (t : Bytes) : Bytes := (t ++ List.replicate n 0).take n

variable {Q : Type} {R : Q → Type} {σ : Type}
/-- The oracle that answers `q` from the next `w q` bytes of the tape and takes them off. -/
def onTape (w : Q → ℕ) (f : ∀ q, Bytes → σ → R q × σ) (q : Q) (h : Bytes × σ) : R q × Bytes × σ :=
  ((f q (next (w q) h.1) h.2).1, h.1.drop (w q), (f q (next (w q) h.1) h.2).2)

end Sylvanite.Pw
