import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
open Common.Hop
noncomputable section
namespace Graupel.Proof.Text
open Classical Function Common
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem via_twice (r : (x : Q) → Prog Q' R' (R x)) (r' : (y : Q') → Prog Z V (R' y)) (p : Prog Q R α) :
    (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
theorem serve_via (r : (x : Q) → Prog Q' R' (R x)) (h : (y : Q') → σ → Prog Z V (R' y × σ)) (p : Prog Q R α) (s : σ) :
    (p.via r).serve h s = p.serve (fun x s => (r x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind (r x) _ s).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem serve_kept {h : (x : Q) → σ → Prog Z V (R x × σ)} {r : (x : Q) → Prog Z V (R x)} {s : σ}
    (e : ∀ x, h x s = (·, s) <$> r x) (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via r := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    refine (congrArg (Prog.bind · _) (e x)).trans ((Law.map_bind ..).trans ?_)
    exact (congrArg _ (funext ih)).trans (Law.bind_assoc ..).symm
theorem then_assoc {γ : Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    p >>= f >>= g = p >>= fun a => f a >>= g := Law.bind_assoc ..
theorem map_then {γ : Type} (f : α → β) (p : Prog Q R α) (g : β → Prog Q R γ) : f <$> p >>= g = p >>= fun a => g (f a) :=
  Law.map_bind ..
theorem then_map {γ : Type} (f : β → γ) (p : Prog Q R α) (g : α → Prog Q R β) : f <$> (p >>= g) = p >>= fun a => f <$> g a :=
  Law.bind_assoc ..
theorem map_twice {γ : Type} (f : β → γ) (g : α → β) (p : Prog Q R α) : f <$> g <$> p = (fun a => f (g a)) <$> p := Law.map_bind ..
theorem pure_then (a : α) (f : α → Prog Q R β) : pure a >>= f = f a := rfl
theorem map_done (f : α → β) (a : α) : f <$> (pure a : Prog Q R α) = pure (f a) := rfl
theorem bind_done {γ : Type} (p : Prog Q R (α × γ)) : (p.bind fun r => .ret (r.1, r.2)) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_then (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := Law.serve_bind ..
theorem serve_map (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
    (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := Law.serve_bind ..
theorem serve_along {τ : Type} {H : (x : Q) → τ → Prog Z V (R x × τ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} (φ : σ → τ)
    (e : ∀ x s, H x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (p : Prog Q R α) (s : σ) :
    p.serve H (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine (congrArg (Prog.bind · _) (e x s)).trans ((Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc (h x s) ..).symm))
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem serve_const {κ : Type} (h : κ → (x : Q) → σ → Prog Z V (R x × σ)) (c : κ) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (t : κ × σ) => (fun r => (r.1, t.1, r.2)) <$> h t.1 x t.2) (c, s) = (fun r => (r.1, c, r.2)) <$> p.serve (h c) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc (h c x s) ..).symm)
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b) s
  | ask x k ih => exact leaves_bind (p := h x s) (leaves_true _) fun r _ => ih r.1 (u r.1) r.2
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact leaves_bind (p := r x) (leaves_true _) fun y _ => ih y (u y)
theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P p) (h' : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind h h'
theorem lazy_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => (h g).trans (by simp)
theorem fixed_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
end Graupel.Proof.Text
