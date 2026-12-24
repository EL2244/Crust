import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
open Common Common.Coin
noncomputable section
namespace Moulin.Proof.Taken.Grant
open Classical Shared.Games Common
open Common (Layer)
variable {I Q I' Q' E E' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}

def Walk (S : Q → Prop) : Common.Prog Q R β → (β → Prop) → Prop
  | .ret b, P => P b
  | .draw _ k, P => ∀ b, Walk S (k b) P
  | .ask x k, P => S x ∧ ∀ r, Walk S (k r) P
variable {S : Q → Prop} {S' : Q' → Prop}
theorem Walk.bind {p : Common.Prog Q R β} {P} {f : β → Common.Prog Q R γ} {P'} (h : Walk S p P) (hf : ∀ b, P b → Walk S (f b) P') :
    Walk S (p >>= f) P' := by
  induction p with
  | ret b => exact hf b h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
abbrev Only (S : Q → Prop) (p : Common.Prog Q R β) : Prop := Walk S p fun _ => True
theorem Only.pure (b : β) : Only S (Pure.pure b : Common.Prog Q R β) := trivial
theorem Only.bind {p : Common.Prog Q R β} {f : β → Common.Prog Q R γ} (h : Only S p) (hf : ∀ b, Only S (f b)) : Only S (p >>= f) :=
  Walk.bind h fun b _ => hf b
theorem Only.map {p : Common.Prog Q R β} (f : β → γ) (h : Only S p) : Only S (f <$> p) := h.bind fun _ => trivial
theorem Only.call {x : Q} (h : S x) : Only S (Common.call x : Common.Prog Q R (R x)) := ⟨h, fun _ => trivial⟩

def Path (S : Q → Prop) : Coin.Prog Q R β → (β → Prop) → Prop
  | .ret b, P => P b
  | .coin _ k, P => ∀ b, Path S (k b) P
  | .ask x k, P => S x ∧ ∀ r, Path S (k r) P
theorem Path.bind {p : Coin.Prog Q R β} {P} {f : β → Coin.Prog Q R γ} {P'} (h : Path S p P) (hf : ∀ b, P b → Path S (f b) P') :
    Path S (p >>= f) P' := by
  induction p with
  | ret b => exact hf b h
  | coin q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Path.map {p : Coin.Prog Q R β} {f : β → γ} {P} (h : Path S p fun b => P (f b)) : Path S (f <$> p) P :=
  h.bind fun _ e => e
theorem Path.mono {S₀ : Q → Prop} {p : Coin.Prog Q R β} {P P'} (h : Path S₀ p P) (f : ∀ x, S₀ x → S x) (g : ∀ b, P b → P' b) :
    Path S p P' := by
  induction p with
  | ret b => exact g b h
  | coin q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨f x h.1, fun r => ih r (h.2 r)⟩
theorem Path.renamed {g : (x : Q) → Coin.Prog Q' R' (R x)} (hg : ∀ x, S x → Path S' (g x) fun _ => True) {p : Coin.Prog Q R β}
    (hp : Path S p fun _ => True) : Path S' (Prod.fst <$> p.serve (fun x u => (·, u) <$> g x) ()) fun _ => True := by
  refine .map ?_
  induction p with
  | ret b => trivial
  | coin q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (Path.map (P := fun _ => True) (hg x hp.1)).bind fun r _ => ih r.1 (hp.2 r.1)
end Moulin.Proof.Taken.Grant
