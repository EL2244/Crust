import MoulinUnaided.Refused.Keyed.First.Statement
import MoulinUnaided.Witness.ActivePlay
import MoulinUnaided.Witness.ActiveReshare
/-! # The screen lets an honest run pass

The relay and the forger of `ActivePlay` and the relay of `ActiveReshare`, behind the screen. The first relay plays a key generation, a batch and one attempt to a signature, with one corrupt
party of three. The chances are positive along one path, which shows that the screen refuses no step of these runs, and nothing on how often they end. -/
noncomputable section
namespace MoulinUnaided.Active.Keyed
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Joined
open OneKey.Played (caps limits Codes relay forger)
/-- **Both runs pass behind the screen.** -/
def Passes : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ (board caps T limits 4).delivered (Played.handing a b (relay T num msg)) ∧
    0 < forgery party F₀ Ψ (Played.handing a b (forger T num msg))
/-- **The forger also wins behind the screen under any tools that read the keys.** -/
def PassesFirst : Prop := ∀ (K₀ X X' : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (T : KeysFirst.Publics κ σ → OneKey.Tools OneKey.Played.G₃) (num : KeysFirst.Publics κ σ → _) msg (party : Fin σ.U → Fin 3) (tag : KeysFirst.Publics κ σ → X → X') F₀
  (Ψ : KeysFirst.Storing T) a b, (∀ e, Codes (T e) (num e)) → party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < KeysFirst.Keyed.forgery party tag F₀ Ψ fun e => Played.handing a b (forger (T e) (num e) msg)
open Reshared in
/-- **The relay of `ActiveReshare` passes behind the screen**: a key generation and a resharing up to the stored share of the honest new party, on fixed values. -/
def Reshares : Prop := ∀ T old sid (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 5) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a, Names T old sid → Laid party a →
  κ.failure < 1 / 6 → 0 < chance party F₀ Ψ (fun r _ => pure r) (moving old sid (exchanges old sid a))
end MoulinUnaided.Active.Keyed
