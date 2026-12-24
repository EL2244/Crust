import Cost.Proof.Wire
import Moulin.Counted.TightLaw
import MoulinMajority.Counted.Proof.Programs.LawSplit
open Common Cost
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Function Shared.Games Shared.GamesMoulin Common Cost.Tight
open Common (Layer)
open Quantum (Same)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {P P' : Z → Prop} {n : ℕ}

def Only (P : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw .. => False | .ask z k => P z ∧ ∀ v, Only P (k v)
namespace Only
theorem noDraw : ∀ {p : Prog Z V α}, Only P p → NoDraw p
  | .ret _, _ => trivial | .ask _ _, h => fun v => noDraw (h.2 v)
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
    mean' ν h φ ((p.via fun y => call (R := Two R' V) (Sum.inr y)).bind k) T s = avg (lazyT ν p T) fun r => mean' ν h φ (k r.1) r.2 s
  | .ret a, T => (avg_pure (a, T) fun r => mean' ν h φ (k r.1) r.2 s).symm
  | .draw q f, T => (mean_draw' ..).trans ((congrArg _ (funext fun b => mean_side k (f b) T)).trans (avg_bind' ..).symm)
  | .ask z f, T => by
    change mean' ν h φ (.ask (.inr z) fun v => ((f v).via fun y => call (R := Two R' V) (Sum.inr y)).bind k) T s = _
    cases e : T z with
    | some v => rw [mean_old' e, lazyT_ask_some f e]; exact mean_side k (f v) T
    | none => rw [mean_new' e, lazyT_ask_none f e, avg_bind']; exact congrArg _ (funext fun v => mean_side k (f v) _)
structure Pieces (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (route : (z : Z) → Prog Z' V' (V z)) (owner : Z' → Z) : Prop where
  only : ∀ z, Only (owner · = z) (route z)
  law : ∀ z, lazy ν' (route z) (fun _ => none) = ν z
variable {ν' : (z : Z') → PMF (V' z)} {route : (z : Z) → Prog Z' V' (V z)} {owner : Z' → Z}
theorem mean_route (H : Pieces ν ν' route owner) (p : Prog (Q' ⊕ Z) (Two R' V) γ) : ∀ (T : Tab V) (T' : Tab V') s,
    (∀ z, (T z = none ∧ ∀ u, owner u = z → T' u = none) ∨ ∃ v, T z = some v ∧ ∀ U, Common.Ext T' U → lazyT ν' (route z) U = .pure (v, U)) →
    mean' ν h φ p T s = mean' ν' h φ (p.via (through route)) T' s := by
  induction p with
  | ret a => exact fun T T' s _ => (mean_ret' a).trans (mean_ret' a).symm
  | draw l k ih => exact fun T T' s H => (mean_draw' ..).trans ((congrArg _ (funext fun b => ih b T T' s H)).trans (mean_draw' ..).symm)
  | ask x k ih =>
    intro T T' s t
    rcases x with x | z
    · refine Eq.trans ?_ (mean_below' (V := V') x fun r => (k r).via (through route)).symm
      rw [mean_below']; exact congrArg _ (funext fun r => ih r.1 T T' r.2 t)
    refine Eq.trans ?_ (mean_side (fun v => (k v).via (through route)) (route z) T').symm
    rcases t z with ⟨a, b⟩ | ⟨v, a, b⟩
    · rw [mean_new' a, ← H.law z, (H.only z).lazy _ T' fun u e => (b u e).symm, lazy_eq_map, avg_map]
      refine avg_same' _ fun r hr => ih _ _ _ s fun y => ?_
      by_cases c : y = z
      · subst c; exact .inr ⟨r.1, update_self .., fun U e => Common.again (H.only y).noDraw hr e⟩
      rw [update_of_ne c]
      refine (t y).imp (fun q => ⟨q.1, fun u e => ?_⟩) fun ⟨v, a, b⟩ => ⟨v, a, fun U e => b U ((grows _ _ r hr).trans e)⟩
      rw [(H.only z).off T' r hr u fun e' => c (e.symm.trans e'), q.2 u e]
    · rw [mean_old' a, b T' (Ext.refl _), avg_pure]; exact ih _ T T' s t
theorem eq_of_avg {p q : PMF α} (e : ∀ φ, avg p φ = avg q φ) : p = q := PMF.ext fun a => by
  have := e fun b => if b = a then 1 else 0
  simpa [avg] using this
theorem same_of_mean {p : Prog (Q' ⊕ Z) (Two R' V) γ} {p' : Prog (Q' ⊕ Z') (Two R' V') γ}
    (e : ∀ (σ : Type) (h : (x : Q') → σ → PMF (R' x × σ)) φ s, mean' ν h φ p (fun _ => none) s = mean' ν' h φ p' (fun _ => none) s) :
    Same (aside ν p) (aside ν' p') := fun σ h s => eq_of_avg fun φ => by rw [avg_aside, avg_aside]; exact e σ h φ s
theorem via_serve {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q') → Prog Q'' R'' (R' x)) (f : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) : ∀ s, (p.serve f s).via g = p.serve (fun x s => (f x s).via g) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem split_same {L : Layer I R α I' R' α'} {route : (z : L.Z) → Prog Z' V' (L.V z)} {owner : Z' → L.Z}
    (H : Pieces L.ν ν' route owner) (A : I → Prog Q R α) (i : I') : Same (L.run A i) ((split L ν' route).run A i) := by
  rw [split_eq]
  refine same_of_mean fun σ h φ s => (mean_route H _ _ (fun _ => none) s fun _ => .inl ⟨rfl, fun _ _ => rfl⟩).trans ?_
  refine congrArg (mean' ν' h φ · _ s) ((_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun y => (_root_.Cost.via_bind _ _ _).trans ?_)))
  rw [via_serve]; rfl
end MoulinMajority.Counted.Programs
