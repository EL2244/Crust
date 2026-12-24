import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Link.ComCoinDefer
import Moulin.Proof.Majority.Roster.LoneChainBase
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_sample)
open Moulin.Engine.Maj.Com (val_call)
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.KeyStore (Ring Source)
open MoulinUnaided.Whole.KeyStore.Chain (Sure sure_pure sure_bind sure_call sure_sample look_cons)
variable {β γ τ Q : Type} {R : Q → Type}

section
variable (h h' : (x : Q) → τ → PMF (R x × τ))
def Both (p : Prog Q R β) (t : τ) (P : β → τ → Prop) : Prop := (∀ g, val h g p t = val h' g p t) ∧ Sure h p t P
variable {h h'} {t : τ} {P P' : β → τ → Prop}
theorem both_pure {a : β} (e : P a t) : Both h h' (pure a) t P := ⟨fun _ => (val_pure ..).trans (val_pure ..).symm, sure_pure e⟩
theorem Both.mono {p : Prog Q R β} (e : Both h h' p t P) (i : ∀ a t, P a t → P' a t) : Both h h' p t P' := ⟨e.1, e.2.mono i⟩
theorem both_bind {p : Prog Q R γ} {f : γ → Prog Q R β} (e : Both h h' p t fun a t => Both h h' (f a) t P) :
    Both h h' (p >>= f) t P := by
  refine ⟨fun g => ?_, sure_bind (e.2.mono fun _ _ q => q.2)⟩
  rw [val_bind, val_bind, ← e.1]
  exact Moulin.Base.mean_congr _ fun r hr => (e.2 r hr).1 g
theorem both_map {p : Prog Q R γ} {f : γ → β} (e : Both h h' p t fun a t => P (f a) t) : Both h h' (f <$> p) t P :=
  both_bind (e.mono fun _ _ k => both_pure k)
theorem both_call {x : Q} {P : R x → τ → Prop} (q : h x t = h' x t) (e : ∀ r ∈ (h x t).support, P r.1 r.2) :
    Both h h' (call x) t P := ⟨fun g => by rw [val_call, val_call, q], sure_call e⟩
theorem both_sample {p : PMF β} (e : ∀ a, P a t) : Both h h' (sample p) t P :=
  ⟨fun _ => (val_sample ..).trans (val_sample ..).symm, sure_sample e⟩
end

end MoulinUnaided.Whole.CrsLayer.Fourth
