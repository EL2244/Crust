import Moulin.Proof.Engine.Bridge
import Moulin.Proof.Engine.Inner
open Common
noncomputable section
namespace Moulin.Base.Four.Wit.Walk
open Classical Finset
open Common (ofCoins Tab lazy Two)
variable {Z Z' Q β γ σ : Type} {V : Z → Type} {R : Q → Type}

/-- The program can return `a` when `O` answers its calls. -/
inductive Walk (O : (z : Z) → V z) : Prog Z V β → β → Prop
  | ret (a : β) : Walk O (.ret a) a
  | draw {δ : Type} {p : PMF δ} {k a} (b : δ) : b ∈ p.support → Walk O (k b) a → Walk O (.draw p k) a
  | ask {z k a} : Walk O (k (O z)) a → Walk O (.ask z k) a
variable {O : (z : Z) → V z}
theorem Walk.pure (a : β) : Walk O (Pure.pure a) a := .ret a
theorem Walk.bind {p : Prog Z V β} {f : β → Prog Z V γ} {a b} (h : Walk O p a) (h' : Walk O (f a) b) :
    Walk O (p >>= f) b := by
  induction h with
  | ret a => exact h'
  | draw b hb _ ih => exact .draw b hb (ih h')
  | ask _ ih => exact .ask (ih h')
theorem Walk.map {p : Prog Z V β} {a} (f : β → γ) (h : Walk O p a) : Walk O (f <$> p) (f a) := h.bind (.pure _)
theorem Walk.lazy {ν : (z : Z) → PMF (V z)} (hO : ∀ z, O z ∈ (ν z).support) {p : Prog Z V β} {a} (h : Walk O p a)
    (T : Tab V) (hT : ∀ z v, T z = some v → v = O z) : a ∈ (Common.lazy ν p T).support := by
  induction h generalizing T with
  | ret a => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw b hb _ ih => exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih T hT⟩
  | @ask z k a _ ih =>
    cases hz : T z with
    | some v => rw [lazy_ask_some k hz, hT z v hz]; exact ih T hT
    | none =>
      rw [lazy_ask_none k hz]
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨O z, hO z, ih _ fun z' v h => ?_⟩
      by_cases e : z' = z
      · subst e; rw [Function.update_self] at h; exact (Option.some.inj h).symm
      · rw [Function.update_of_ne e] at h; exact hT z' v h
variable (O) in
def Under (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R β) (s : σ) (a : β) (s' : σ) : Prop :=
  Walk O (p.serve h s) (a, s')
section
variable {h : (x : Q) → σ → Prog Z V (R x × σ)} {s s' s'' : σ}
theorem Under.pure (a : β) : Under O h (Pure.pure a) s a s := .ret _
theorem Under.bind {p : Prog Q R β} {f : β → Prog Q R γ} {a b} (w : Under O h p s a s') (w' : Under O h (f a) s' b s'') :
    Under O h (p >>= f) s b s'' := by
  unfold Under
  rw [Engine.Bridge.fserve_bind]
  exact Walk.bind w w'
theorem Under.map {p : Prog Q R β} {a} (f : β → γ) (w : Under O h p s a s') : Under O h (f <$> p) s (f a) s' := w.bind (.pure _)
theorem Under.call {x : Q} {r} (w : Walk O (h x s) (r, s')) : Under O h (Common.call x) s r s' := Walk.bind w (.ret _)
theorem Under.sample {p : PMF β} {b} (hb : b ∈ p.support) : Under O h (Common.sample p) s b s := .draw b hb (.ret _)
end

end Moulin.Base.Four.Wit.Walk
