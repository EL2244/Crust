import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
namespace Rime.Counted.Library.Programs
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
variable {α γ Q : Type} {R : Q → Type}

def port (call : _root_.Cost.Rep Q) (reply : (x : Q) → _root_.Cost.Rep (R x)) (o : Q → Bool) (fee : Q → ℕ) : Port Q R :=
  ⟨fun x u => ∃ v, u = .inl v ∧ call x v ∧ (v.fst = num 0 ↔ o x), reply, fee⟩

end Rime.Counted.Library.Programs
