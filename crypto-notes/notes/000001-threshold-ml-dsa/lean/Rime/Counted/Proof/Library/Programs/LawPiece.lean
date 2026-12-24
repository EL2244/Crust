import Common.Hops.Proof.Eval
import Cost.Proof.Wire
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Counted.Proof.Library.TightLaw
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common Cost Cost.Tight
noncomputable section
namespace Rime.Counted.Library.Programs
open Classical Function Shared.Games Shared.GamesRime Common Cost.Tight
open Common (Layer)
open Quantum (Same)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {P P' : Z → Prop} {n : ℕ}

def Only (P : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask z k => P z ∧ ∀ v, Only P (k v)
namespace Only
theorem noDraw : ∀ {p : Prog Z V α}, Only P p → NoDraw p
  | .ret _, _ => trivial | .ask _ _, h => fun v => noDraw (h.2 v)
theorem mono (e : ∀ z, P z → P' z) : ∀ {p : Prog Z V α}, Only P p → Only P' p
  | .ret _, _ => trivial | .ask _ _, h => ⟨e _ h.1, fun v => mono e (h.2 v)⟩
theorem bind {f : α → Prog Z V β} (u : ∀ a, Only P (f a)) : ∀ {p : Prog Z V α}, Only P p → Only P (p.bind f)
  | .ret a, _ => u a | .ask _ _, h => ⟨h.1, fun v => bind u (h.2 v)⟩
theorem map (f : α → β) {p : Prog Z V α} (h : Only P p) : Only P (f <$> p) := bind (f := fun a => .ret (f a)) (fun _ => trivial) h
theorem call {z : Z} (h : P z) : Only P (Common.call (R := V) z) := ⟨h, fun _ => trivial⟩
theorem each : ∀ {n : ℕ} {f : Fin n → Prog Z V α}, (∀ i, Only P (f i)) → Only P (Common.each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => bind (fun _ => map _ (each fun i => h i.succ)) (h 0)
theorem lazy : ∀ {p : Prog Z V α}, Only P p → ∀ T T', (∀ z, P z → T z = T' z) → Common.lazy ν p T = Common.lazy ν p T'
  | .ret _, _, _, _, _ => rfl
  | .ask z k, h, T, T', e => by
    cases a : T z with
    | some v => rw [lazy_ask_some k a, lazy_ask_some k (e z h.1 ▸ a)]; exact lazy (h.2 v) T T' e
    | none =>
      rw [lazy_ask_none k a, lazy_ask_none k (e z h.1 ▸ a)]
      refine congrArg _ (funext fun v => lazy (h.2 v) _ _ fun y hy => ?_)
      by_cases c : y = z
      · subst c; rw [update_self, update_self]
      · rw [update_of_ne c, update_of_ne c, e y hy]
theorem off : ∀ {p : Prog Z V α}, Only P p → ∀ T, ∀ r ∈ (lazyT ν p T).support, ∀ z, ¬ P z → r.2 z = T z
  | .ret _, _, T, r, hr, z, _ => by rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; rw [hr]
  | .ask y k, h, T, r, hr, z, hz => by
    cases a : T y with
    | some v => rw [lazyT_ask_some k a] at hr; exact off (h.2 v) T r hr z hz
    | none =>
      rw [lazyT_ask_none k a, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      rw [off (h.2 v) _ r hv z hz, update_of_ne fun c : z = y => hz (c ▸ h.1)]
end Only
theorem lazy_each : ∀ {n : ℕ} {f : Fin n → Prog Z V α} (P : Fin n → Z → Prop), (∀ i, Only (P i) (f i)) →
    (∀ i j z, P i z → P j z → i = j) → ∀ T, lazy ν (each n f) T = each n fun i => lazy ν (f i) T
  | 0, _, _, _, _, _ => rfl
  | n + 1, f, P, h, d, T => by
    rw [each, each, lazy_bind, lazy_eq_map]
    change _ = PMF.bind _ _
    rw [PMF.bind_map]
    refine bind_congr_on fun r hr => ?_
    refine (lazy_map (fun v => (Fin.cons r.1 v : Fin (n + 1) → α)) (each n fun i => f i.succ) r.2).trans ?_
    rw [lazy_each (fun i => P i.succ) (fun i => h _) (fun i j z a b => Fin.succ_injective _ (d _ _ z a b))]
    rw [show (fun i : Fin n => lazy ν (f i.succ) r.2) = fun i => lazy ν (f i.succ) T from funext fun i =>
      (h _).lazy _ _ fun z a => (h 0).off T r hr z fun b => Fin.succ_ne_zero i (d _ _ z a b)]
    rfl
theorem lazy_call (z : Z) : lazy ν (call z) (fun _ => none) = ν z := (lazy_ask_none _ rfl).trans (PMF.bind_pure _)

variable {h : (x : Q') → σ → PMF (R' x × σ)} {φ : γ × σ → ℝ≥0∞} {s : σ}
theorem mean_side (k : α → Prog (Q' ⊕ Z) (Two R' V) γ) : ∀ (p : Prog Z V α) T,
    _root_.Cost.Tight.mean ν h φ ((p.via fun y => call (R := Two R' V) (Sum.inr y)).bind k) T s = avg (lazyT ν p T) fun r => _root_.Cost.Tight.mean ν h φ (k r.1) r.2 s
  | .ret a, T => (avg_pure (a, T) fun r => _root_.Cost.Tight.mean ν h φ (k r.1) r.2 s).symm
  | .draw q f, T => (mean_draw ..).trans ((congrArg _ (funext fun b => mean_side k (f b) T)).trans (avg_bind' ..).symm)
  | .ask z f, T => by
    change _root_.Cost.Tight.mean ν h φ (.ask (.inr z) fun v => ((f v).via fun y => call (R := Two R' V) (Sum.inr y)).bind k) T s = _
    cases e : T z with
    | some v => rw [mean_old e, lazyT_ask_some f e]; exact mean_side k (f v) T
    | none => rw [mean_new e, lazyT_ask_none f e, avg_bind']; exact congrArg _ (funext fun v => mean_side k (f v) _)
variable {ν' : (z : Z') → PMF (V' z)}
theorem eq_of_avg {p q : PMF α} (e : ∀ φ, avg p φ = avg q φ) : p = q := PMF.ext fun a => by
  have := e fun b => if b = a then 1 else 0
  simpa [avg] using this
theorem same_of_mean {p : Prog (Q' ⊕ Z) (Two R' V) γ} {p' : Prog (Q' ⊕ Z') (Two R' V') γ}
    (e : ∀ (σ : Type) (h : (x : Q') → σ → PMF (R' x × σ)) φ s, _root_.Cost.Tight.mean ν h φ p (fun _ => none) s = _root_.Cost.Tight.mean ν' h φ p' (fun _ => none) s) :
    Same (aside ν p) (aside ν' p') := fun σ h s => eq_of_avg fun φ => by rw [avg_aside, avg_aside]; exact e σ h φ s
theorem via_serve {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q') → Prog Q'' R'' (R' x)) (f : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) : ∀ s, (p.serve f s).via g = p.serve (fun x s => (f x s).via g) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
end Rime.Counted.Library.Programs
