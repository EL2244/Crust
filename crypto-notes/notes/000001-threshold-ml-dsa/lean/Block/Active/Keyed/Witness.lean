import Block.Active.Keyed.Statement
import Block.Active.Witness.Play
/-! # The screen and the refusals let an honest run pass

The relay and the forger of `Block/Active/Witness/Play`, behind the refusals and the screen. The relay plays a key generation with one corrupt party of three, a block
and one attempt to a signature. The chances are positive along one path, which shows that the refusals and the screen let this run end, and nothing on how often. -/
noncomputable section
namespace MoulinBlock.Active.Keyed
open Common Common.Threshold Common.Channels Moulin Block Block.Joined
open MoulinUnaided (Octets)
open Block.Active.Played (caps limits Codes relay forger handing signed)
def Plays [Params] : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ signed (ruled (handing a b (relay T num msg))) ∧
    0 < chance party F₀ Ψ ((board caps T limits 4).bearing.unanswered 4) (ruled (handing a b (forger T num msg)))
/-- **Both runs pass behind the refusals and the screen**, at both parameter sets. -/
def Passes : Prop := @Plays .small ∧ @Plays .large
end MoulinBlock.Active.Keyed
