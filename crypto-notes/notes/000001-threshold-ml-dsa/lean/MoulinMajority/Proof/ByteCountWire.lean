import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority.Byte
open Classical Shared.Games Common MoulinMajority
variable {G : Setup} {β γ δ : Type}

theorem wc_bind_eq (p : W G β) (f : β → W G γ) (s : Wires G) :
    (p >>= f) s = (p s).bind fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
  show (p s).bind _ = _
  congr 1
  funext r
  rcases r with ⟨_ | x, s'⟩ <;> rfl

end MoulinMajority.Byte
