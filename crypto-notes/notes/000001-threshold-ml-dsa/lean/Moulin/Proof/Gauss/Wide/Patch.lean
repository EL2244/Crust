import Common.Hops.Proof.ExpandA.SwapBase
import Shared.Games.Base.Mean
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.ExpandA.Swap
noncomputable section
namespace Shared.Gauss.Wide.Patched
open Classical Function Shared.Games Common
section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
def Over (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
def pin (T : Tab V) (z : Z) : Prog Z V (V z) := (T z).elim (.ask z .ret) .ret
theorem over_update {T₀ T : Tab V} (h : Over T₀ T) {z : Z} (e : T z = none) (v : V z) : Over T₀ (update T z (some v)) := fun y u hu => by
  have : y ≠ z := fun x => by subst x; rw [h y u hu] at e; cases e
  rw [update_of_ne this]; exact h y u hu
theorem pinned {T₀ : Tab V} (p : Prog Z V α) (T : Tab V) (h : Over T₀ T) : lazy ν (p.via (pin T₀)) T = lazy ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T h)
  | ask z k ih =>
    show lazy ν ((pin T₀ z).bind _) T = _
    unfold pin
    cases e : T₀ z with
    | some v => exact (ih v T h).trans (lazy_ask_some k (h z v e)).symm
    | none =>
      cases e' : T z with
      | some v => exact (lazy_ask_some (fun v => (k v).via (pin T₀)) e').trans ((ih v T h).trans (lazy_ask_some k e').symm)
      | none =>
        exact (lazy_ask_none (fun v => (k v).via (pin T₀)) e').trans
          ((congrArg (ν z).bind (funext fun v => ih v _ (over_update h e' v))).trans (lazy_ask_none k e').symm)
def After (t : Prog Z V α) (Q : α → Tab V → Prop) : Prop := ∀ (β : Type) (k k' : α → Prog Z V β) T,
  (∀ a T', Over T T' → Q a T' → lazy ν (k a) T' = lazy ν (k' a) T') → lazy ν (t >>= k) T = lazy ν (t >>= k') T
variable {ν}
theorem after_ask (z : Z) (f : V z → α) : After ν (.ask z fun v => .ret (f v)) fun a T => ∃ v, T z = some v ∧ a = f v := fun _ k k' T h => by
  cases e : T z with
  | some v =>
    exact (lazy_ask_some (fun v => k (f v)) e).trans ((h _ T (fun _ _ => id) ⟨v, e, rfl⟩).trans (lazy_ask_some (fun v => k' (f v)) e).symm)
  | none =>
    exact (lazy_ask_none (fun v => k (f v)) e).trans ((congrArg (ν z).bind (funext fun v =>
      h _ _ (over_update (fun _ _ => id) e v) ⟨v, update_self .., rfl⟩)).trans (lazy_ask_none (fun v => k' (f v)) e).symm)
theorem after_each : ∀ {n} {f : Fin n → Prog Z V α} {Q : Fin n → α → Tab V → Prop}, (∀ i, After ν (f i) (Q i)) →
    (∀ i a T T', Over T T' → Q i a T → Q i a T') → After ν (each n f) fun a T => ∀ i, Q i (a i) T
  | 0, _, _, _, _ => fun _ _ _ T h => h _ T (fun _ _ => id) fun i => i.elim0
  | n + 1, f, Q, h, m => fun β k k' T g => by
    simp only [each, LawfulMonad.bind_assoc]
    refine h 0 β _ _ T fun a T₁ o₁ q₁ => after_each (fun i => h i.succ) (fun i => m i.succ) β _ _ T₁ fun v T₂ o₂ q₂ => ?_
    exact g (Fin.cons a v) T₂ (fun z u e => o₂ z u (o₁ z u e)) (Fin.cases (m 0 a T₁ T₂ o₂ q₁) q₂)
theorem early {Y : Type} {RY : Y → Type} {t : Prog Z V β} {Q : β → Tab V → Prop} (ht : After ν t Q) (q : Prog (Y ⊕ Z) (Two RY V) α)
    (k : β → Prog (Y ⊕ Z) (Two RY V) α) (h : ∀ b U, Q b U → (k b).via (beneath (pin U)) = q.via (beneath (pin U))) :
    Quantum.Same (aside ν q) (aside ν ((t.via (R' := Two RY V) fun z => .ask (.inr z) .ret) >>= k)) := fun σ H s => by
  unfold aside
  rw [aside_law, aside_law, serve_seq, outer_lift, ← extra t (q.serve _ s)]
  refine Eq.trans (ht _ _ (fun b => (k b).serve (outer H) s) _ fun b U _ e => ?_) ?_
  · rw [← pinned ν (q.serve _ s) U fun _ _ => id, ← pinned ν ((k b).serve _ s) U fun _ _ => id, ← outer_beneath, ← outer_beneath, h b U e]
  · rw [bind_map_left]
end
end Shared.Gauss.Wide.Patched
