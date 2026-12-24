import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Shared.Games.Base.MeanRime
open Common
noncomputable section
namespace Rime.Wide.Swap
open Classical Function Shared.GamesRime Common
variable {Z Z' Z₁ Z₂ G S α β σ : Type} {V : Z → Type} {V' : Z' → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {RG : G → Type}

theorem via_via (r : (z : Z) → Prog Z' V' (V z)) (r' : (z : Z') → Prog Z₁ V₁ (V' z)) (p : Prog Z V α) :
    (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (via_bind r' (r z) _).trans (congrArg _ (funext ih))
theorem via_call (p : Prog Z V α) : p.via (fun z => .ask z .ret) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)

def Sees (c : Z) (v : V c) : Prog Z V α → α → Prop
  | .ret a, b => a = b
  | .draw .., _ => False
  | .ask z k, b => ∃ h : c = z, Sees c v (k (h ▸ v)) b
theorem Sees.bind {c : Z} {v : V c} {r : Prog Z V α} {a} {f : α → Prog Z V β} {b} (h : Sees c v r a) (h' : Sees c v (f a) b) :
    Sees c v (r >>= f) b := by
  induction r with
  | ret x => obtain rfl : x = a := h; exact h'
  | draw p k ih => exact h.elim
  | ask z k ih => obtain ⟨e, h⟩ := h; exact ⟨e, ih _ h⟩
theorem Sees.each {c : Z} {v : V c} : ∀ {n} {f : Fin n → Prog Z V α} {a : Fin n → α}, (∀ i, Sees c v (f i) (a i)) → Sees c v (Common.each n f) a
  | 0, _, _, _ => funext fun i => i.elim0
  | _ + 1, _, a, h => (h 0).bind ((Sees.each fun i => h i.succ).bind (Fin.cons_self_tail a))
theorem Sees.lazy {ν : (z : Z) → PMF (V z)} {c : Z} {v : V c} {r : Prog Z V α} {a} (h : Sees c v r a) (k : α → Prog Z V β) {T : Tab V}
    (e : T c = some v) : Common.lazy ν (r.bind k) T = Common.lazy ν (k a) T := by
  induction r with
  | ret x => obtain rfl : x = a := h; rfl
  | draw p k ih => exact h.elim
  | ask z f ih => obtain ⟨rfl, h⟩ := h; exact (lazy_ask_some _ e).trans (ih _ h)
def Twin (r r' : Prog Z V α) : Prop := ∃ c, ∀ v : V c, ∃ a, Sees c v r a ∧ Sees c v r' a
theorem twins (ν : (z : Z') → PMF (V' z)) {r r' : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, Twin (r z) (r' z)) (p : Prog Z V α) (T : Tab V') :
    lazy ν (p.via r) T = lazy ν (p.via r') T := by
  induction p generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
  | ask z k ih =>
    obtain ⟨c, hc⟩ := h z
    have step (T : Tab V') (v) (e : T c = some v) : lazy ν ((Prog.ask z k).via r) T = lazy ν ((Prog.ask z k).via r') T := by
      obtain ⟨a, u, u'⟩ := hc v
      exact (u.lazy (fun x => (k x).via r) e).trans ((ih a T).trans (u'.lazy (fun x => (k x).via r') e).symm)
    cases e : T c with
    | some v => exact step T v e
    | none => rw [← fill _ e, ← fill _ e]; exact congrArg (ν c).bind (funext fun v => step _ v (update_self ..))

def Even (ν₁ : (z : Z₁) → PMF (V₁ z)) (r₁ : (z : Z) → Prog Z₁ V₁ (V z)) (ν₂ : (z : Z₂) → PMF (V₂ z)) (r₂ : (z : Z) → Prog Z₂ V₂ (V z)) : Prop :=
  ∀ (β : Type) (p : Prog Z V β), lazy ν₁ (p.via r₁) (fun _ => none) = lazy ν₂ (p.via r₂) fun _ => none
def beneath (r : (z : Z) → Prog Z' V' (V z)) : (y : G ⊕ Z) → Prog (G ⊕ Z') (Two RG V') (Two RG V y)
  | .inl g => .ask (.inl g) .ret
  | .inr z => (r z).via fun y => .ask (.inr y) .ret
def outer (H : (x : G) → σ → PMF (RG x × σ)) : (y : G ⊕ Z) → σ → Prog Z V (Two RG V y × σ)
  | .inl g, s => .draw (H g s) .ret
  | .inr z, s => .ask z fun v => .ret (v, s)
theorem aside_law (ν : (z : Z) → PMF (V z)) (H : (x : G) → σ → PMF (RG x × σ)) (q : Prog (G ⊕ Z) (Two RG V) α) (T : Tab V) (s : σ) :
    lawWith H (Prod.fst <$> q.serve (keeps ν) T) s = lazy ν (q.serve (outer H) s) T := by
  induction q generalizing T s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T s)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg (H g s).bind (funext fun r => ih r.1 T r.2)
    · cases e : T z with
      | some v =>
        refine Eq.trans ?_ ((ih v T s).trans (lazy_ask_some (fun v : V z => Prog.serve (Q := G ⊕ Z) (outer H) (k v) s) e).symm)
        simp only [Prog.serve, keeps, e]; rfl
      | none =>
        refine Eq.trans ?_ (lazy_ask_none (fun v : V z => Prog.serve (Q := G ⊕ Z) (outer H) (k v) s) e).symm
        simp only [Prog.serve, keeps, e]
        exact congrArg (ν z).bind (funext fun v => ih v _ s)
theorem outer_lift (H : (x : G) → σ → PMF (RG x × σ)) (p : Prog Z V α) (s : σ) :
    (p.via (R' := Two RG V) fun y => .ask (.inr y) .ret).serve (outer H) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem outer_beneath (H : (x : G) → σ → PMF (RG x × σ)) (r : (z : Z) → Prog Z' V' (V z)) (q : Prog (G ⊕ Z) (Two RG V) α) (s : σ) :
    (q.via (beneath r)).serve (outer H) s = (q.serve (outer H) s).via r := by
  induction q generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg (Prog.draw (H g s)) (funext fun x => ih x.1 x.2)
    · refine (serve_seq _ _ _ s).trans ?_
      rw [beneath, outer_lift]
      exact (LawfulMonad.bind_assoc (r z) _ _).trans (congrArg (r z).bind (funext fun v => ih v s))
theorem Even.same {ν₁ : (z : Z₁) → PMF (V₁ z)} {r₁ : (z : Z) → Prog Z₁ V₁ (V z)} {ν₂ : (z : Z₂) → PMF (V₂ z)} {r₂ : (z : Z) → Prog Z₂ V₂ (V z)}
    (h : Even ν₁ r₁ ν₂ r₂) (q : Prog (G ⊕ Z) (Two RG V) α) :
    Quantum.Same (aside ν₁ (q.via (beneath r₁))) (aside ν₂ (q.via (beneath r₂))) := fun σ H s => by
  unfold aside; rw [aside_law, aside_law, outer_beneath, outer_beneath]; exact h _ _
end Rime.Wide.Swap
