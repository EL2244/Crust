import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CountsGains
import MoulinMajority.Sealed.OnBytes.Algorithm.Proof
/-! # Two ways in which the reduction asks below: a program on cells, and one extra call -/
noncomputable section
open Classical Finset Function Common Common.Threshold Common.Hop
namespace MoulinMajority.Sealed.OnBytes.Chosen
variable {G : Setup} {α : Type}
def Shape.lifted (p : Cells G α) : Under G α := p.via fun c => .ask (.inr (.inl c)) .ret
def Shape.asked {β : Type} (c : {c : Extra G // c.Ans = β}) : Under G β := .ask (Sum.inr (Sum.inr c.1)) fun r => .ret (cast c.2 r)
end MoulinMajority.Sealed.OnBytes.Chosen
