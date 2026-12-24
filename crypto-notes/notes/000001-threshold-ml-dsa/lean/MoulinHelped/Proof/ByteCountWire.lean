import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Model.Bytes.Wire
import MoulinHelped.Proof.Packed.Base
noncomputable section
namespace MoulinHelped.Byte
open Classical Shared.Games Common MoulinHelped
variable {G : Setup} {β γ δ : Type}

theorem wc_bind_eq (p : W G β) (f : β → W G γ) (s : Wires G) :
    (p >>= f) s = (p s).bind fun r => match r.1 with | some x => f x r.2 | none => .ret (none, r.2) := by
  show (p s).bind _ = _
  congr 1
  funext r
  rcases r with ⟨_ | x, s'⟩ <;> rfl

end MoulinHelped.Byte
