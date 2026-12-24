import MoulinMajority.Sealed.Adaptive.Same.Statement
import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
/-! # Rules for translated programs -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Classical Function Common Common.Hop
variable {α α' β β' ι ι' Q Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {W : Z → Type} {W' : Z' → Type}

/-- p' is the translation of p. -/
structure Carries (q : Q → Q') (r : ∀ x, R' (q x) → R x) (f : α → α') (p : Prog Q R α) (p' : Prog Q' R' α') : Prop where
  out : p' = carried q r f p
namespace Carries
variable {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'} {g : α → α'}
theorem pure {a b} (h : f a = b) : Carries q r f (Pure.pure a) (Pure.pure b) := ⟨h ▸ rfl⟩
theorem bind {p p'} {k : α → Prog Q R β} {k' : α' → Prog Q' R' β'} (hp : Carries q r g p p') (hk : ∀ a, Carries q r f (k a) (k' (g a))) :
    Carries q r f (p >>= k) (p' >>= k') := ⟨by
  rw [hp.1, carried, carried, Hop.via_bind, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun a => (hk a).1)⟩
theorem next {p p' : _} {k : α → Prog Q R β} {k' : α → Prog Q' R' β'} (hp : Carries q r id p p') (hk : ∀ a, Carries q r f (k a) (k' a)) :
    Carries q r f (p >>= k) (p' >>= k') := hp.bind hk
theorem map {p p'} {k : α → β} {k' : α' → β'} (hp : Carries q r g p p') (hk : ∀ a, f (k a) = k' (g a)) : Carries q r f (k <$> p) (k' <$> p') :=
  hp.bind fun a => pure (hk a)
theorem ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p p' s s'} (h : c ↔ c') (hp : c → Carries q r f p p') (hs : ¬ c → Carries q r f s s') :
    Carries q r f (if c then p else s) (if c' then p' else s') := by
  by_cases e : c
  · rw [if_pos e, if_pos (h.1 e)]; exact hp e
  · rw [if_neg e, if_neg fun x => e (h.2 x)]; exact hs e
theorem fork {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p p' s s'} {k : α → Prog Q R β} {k' : α' → Prog Q' R' β'} (h : c ↔ c')
    (hp : Carries q r g p p') (hs : Carries q r g s s') (hk : ∀ a, Carries q r f (k a) (k' (g a))) :
    Carries q r f (if c then p >>= k else s >>= k) (if c' then p' >>= k' else s' >>= k') := ite h (fun _ => hp.bind hk) fun _ => hs.bind hk
/-- One call, where u translates the answer up. -/
theorem ask (x : Q) {u : R x → R' (q x)} (h : ∀ y, u (r x y) = y) : Carries q r u (.ask x .ret) (.ask (q x) .ret) :=
  ⟨congrArg (Prog.ask _) (funext fun y => congrArg Prog.ret (h y).symm)⟩
theorem each {n : ℕ} {p : Fin n → Prog Q R α} {p' : Fin n → Prog Q' R' α'} (h : ∀ j, Carries q r g (p j) (p' j)) :
    Carries q r (fun v j => g (v j)) (each n p) (each n p') := by
  induction n with
  | zero => exact pure (funext fun j => j.elim0)
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure (funext fun j => by cases j using Fin.cases <;> rfl)
theorem mapM {p : ι → Prog Q R α} {p' : ι → Prog Q' R' α} (h : ∀ j, Carries q r id (p j) (p' j)) (l : List ι) :
    Carries q r id (l.mapM p) (l.mapM p') := by
  induction l with
  | nil => exact pure rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure rfl
/-- Calls that are answered by translated programs. -/
theorem via {z : Z → Z'} {w : ∀ x, W' (z x) → W x} {p p'} (hp : Carries q r f p p') {h : (x : Q) → Prog Z W (R x)} {h' : (x : Q') → Prog Z' W' (R' x)}
    (hh : ∀ x, Carries z w id (h x) (r x <$> h' (q x))) : Carries z w f (p.via h) (p'.via h') := by
  rw [hp.1]; clear hp
  induction p with
  | ret a => exact pure rfl
  | draw d k ih => exact ⟨congrArg (Prog.draw d) (funext fun b => (ih b).1)⟩
  | ask x k ih =>
    have := (hh x).bind (f := f) (k := fun y => (k y).via h) (k' := fun y => (carried q r f (k y)).via h') ih
    rwa [bind_map_left] at this
/-- A program whose calls are the same on both sides. -/
theorem same {z : Z → Z'} {w : ∀ x, W' (z x) → W x} (p : Prog Q R β) {h : (x : Q) → Prog Z W (R x)} {h' : (x : Q) → Prog Z' W' (R x)}
    (hh : ∀ x, Carries z w id (h x) (h' x)) : Carries z w id (p.via h) (p.via h') := by
  induction p with
  | ret a => exact pure rfl
  | draw d k ih => exact ⟨congrArg (Prog.draw d) (funext fun b => (ih b).1)⟩
  | ask x k ih => exact (hh x).bind (k := fun y => (k y).via h) (k' := fun y => (k y).via h') ih
/-- The result may be translated back. -/
theorem back {p p'} (hp : Carries q r f p p') {u : β' → β} (h : ∀ b, u (f b) = b) : Carries q r id p (u <$> p') := by
  have := hp.map (f := id) (k := id) (k' := u) fun b => (h b).symm
  rwa [id_map] at this
theorem eval {p p'} (hp : Carries q r f p p') (e : (x : Q') → R' x) : eval e p' = f (eval (fun x => r x (e (q x))) p) := by
  rw [hp.1, carried, eval_map, eval_via]; rfl
end Carries
end MoulinMajority.Adaptive.Sealed
