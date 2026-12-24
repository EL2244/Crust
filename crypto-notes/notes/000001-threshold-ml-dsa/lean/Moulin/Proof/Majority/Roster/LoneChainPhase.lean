import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Proof.Majority.Field
open Common
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_ret val_draw val_ask val_le_one avg_map avg_bind' avg_mono avg_comm avg_const avg_add)
variable {α β ι X σ τ κ : Type}

def Couples (p : PMF (β × σ)) (p' : PMF (β × τ)) (Rel : σ → τ → Prop) : Prop :=
  ∀ f f', (∀ r s t, Rel s t → f (r, s) ≤ f' (r, t)) → avg p f ≤ avg p' f'
theorem Couples.map {γ : Type} {Rel : σ → τ → Prop} (p : PMF γ) {g : γ → β × σ} {g' : γ → β × τ}
    (h : ∀ c ∈ p.support, (g c).1 = (g' c).1 ∧ Rel (g c).2 (g' c).2) : Couples (p.map g) (p.map g') Rel := fun f f' hf => by
  rw [avg_map, avg_map]
  refine Hop.avg_le_avg fun c hc => ?_
  have := hf (g c).1 _ _ (h c hc).2
  rwa [Prod.mk.eta, (h c hc).1, Prod.mk.eta] at this
theorem Couples.pure {Rel : σ → τ → Prop} {b : β} {s t} (h : Rel s t) : Couples (.pure (b, s)) (.pure (b, t)) Rel :=
  fun _ _ hf => by rw [avg_pure, avg_pure]; exact hf _ _ _ h
theorem Couples.bind {γ : Type} {Rel : σ → τ → Prop} (p : PMF γ) {g : γ → PMF (β × σ)} {g' : γ → PMF (β × τ)}
    (h : ∀ c, Couples (g c) (g' c) Rel) : Couples (p.bind g) (p.bind g') Rel := fun f f' hf => by
  rw [avg_bind', avg_bind']; exact avg_mono _ fun c => h c f f' hf
theorem Couples.after {γ σ' τ' : Type} {Rel : σ → τ → Prop} {Rel' : σ' → τ' → Prop} {p : PMF (γ × σ)} {p' : PMF (γ × τ)}
    (h : Couples p p' Rel) (a : γ → β) {g : σ → σ'} {g' : τ → τ'} (e : ∀ s t, Rel s t → Rel' (g s) (g' t)) :
    Couples (p.map fun r => (a r.1, g r.2)) (p'.map fun r => (a r.1, g' r.2)) Rel' := fun f f' hf => by
  rw [avg_map, avg_map]; exact h _ _ fun r s t k => hf _ _ _ (e s t k)

end MoulinUnaided.Whole.KeyStore.Chain
