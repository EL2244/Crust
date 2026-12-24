import Orc.Subst
import Orc.Under
/-! Basic facts on subst, Rets and Budget. -/
namespace MlDsa.Cover
open Skel Skel.Prog Skel.Dist MlDsa.Orc Classical
variable {Q Q' Q'' A B α β τ : Type}

theorem subst_ask (f : Q → Prog Q' A A) (q : Q) (k : A → Prog Q A α) : subst f (.ask q k) = (f q).bind fun a => subst f (k a) := rfl
theorem subst_bind (f : Q → Prog Q' A A) (T : Prog Q A α) (g : α → Prog Q A β) :
    subst f (T.bind g) = (subst f T).bind fun a => subst f (g a) := by
  induction T with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, subst, bind_bind, ih]
  | coin d k ih => simp only [Prog.bind, subst, ih]
theorem subst_map (f : Q → Prog Q' A A) (T : Prog Q A α) (g : α → β) : subst f (T.map g) = (subst f T).map g := subst_bind ..
theorem subst_mapM (f : Q → Prog Q' A A) (g : α → Prog Q A β) (l : List α) :
    subst f (l.mapM g) = l.mapM fun a => subst f (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapM_cons', subst_bind, subst_map, ih]
theorem mapQ_eq_subst (e : Q → Q') (T : Prog Q A α) : T.mapQ e = subst (fun q => .ask (e q) .ret) T := by
  induction T with
  | ret a => rfl
  | ask q k ih => simp only [subst, mapQ, Prog.bind, ih]
  | coin d k ih => simp only [subst, mapQ, ih]
/-! ### Rets -/
theorem rets_fail (p : α → Prop) : Rets p (Prog.fail : Prog Q A α) := fun b _ => b.elim
theorem rets_true (T : Prog Q A α) : Rets (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b
theorem Rets.mono {p p' : α → Prop} {T : Prog Q A α} (h : Rets p T) (hp : ∀ a, p a → p' a) : Rets p' T := by
  induction T with
  | ret a => exact hp a h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem Rets.bind {p : α → Prop} {p' : β → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : Rets p T)
    (hf : ∀ a, p a → Rets p' (f a)) : Rets p' (T.bind f) := by
  induction T with
  | ret a => exact hf a h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem rets_bind {p' : β → Prop} (T : Prog Q A α) {f : α → Prog Q A β} (hf : ∀ a, Rets p' (f a)) : Rets p' (T.bind f) :=
  (rets_true T).bind fun a _ => hf a
theorem Rets.map {p : α → Prop} {p' : β → Prop} {T : Prog Q A α} {f : α → β} (h : Rets p T) (hf : ∀ a, p a → p' (f a)) :
    Rets p' (T.map f) := h.bind hf
theorem rets_map {p' : β → Prop} (T : Prog Q A α) {f : α → β} (hf : ∀ a, p' (f a)) : Rets p' (T.map f) := rets_bind T hf
theorem rets_askAll (l : List Q) : Rets (fun r => r.length = l.length) (Problems.askAll l : Prog Q A _) := by
  induction l with
  | nil => exact rfl
  | cons a l ih => exact fun y => ih.map fun r hr => by simp [hr]
/-- An invariant of the wrapper's state, and the results of T. -/
theorem Rets.via {C : Type} {p : α → Prop} {I : τ → Prop} {impl : τ → C → Prog Q A (B × τ)}
    (hi : ∀ t q, I t → Rets (fun r => I r.2) (impl t q)) {T : Prog C B α} (h : Rets p T) {t : τ} (ht : I t) :
    Rets (fun r => p r.1 ∧ I r.2) (T.via impl t) := by
  induction T generalizing t with
  | ret a => exact ⟨h, ht⟩
  | ask q k ih => exact (hi t q ht).bind fun r hr => ih r.1 (h r.1) hr
  | coin d k ih => exact fun b hb => ih b (h b hb) ht
theorem Rets.gives {p : α → Prop} {T : Prog Q A α} (h : Rets p T) {O : Q → A} {a : α} (ha : Gives O T a) : p a := by
  induction T with
  | ret b => rw [show a = b from ha]; exact h
  | ask q k ih => exact ih _ (h _) ha
  | coin d k => exact ha.elim
/-! ### Budget -/
theorem budget_subst {c : Q → Nat} {c' : Q' → Nat} {f : Q → Prog Q' A A} (hf : ∀ q, Budget c' (f q) (c q)) {T : Prog Q A α}
    {n : Nat} (h : Budget c T n) : Budget c' (subst f T) n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => have := h.1; exact ((hf q).bind fun a => ih a (h.2 a)).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_mapQ {c : Q → Nat} {c' : Q' → Nat} {e : Q → Q'} (he : ∀ q, c' (e q) ≤ c q) {T : Prog Q A α} {n : Nat}
    (h : Budget c T n) : Budget c' (T.mapQ e) n := by
  rw [mapQ_eq_subst]; refine budget_subst (fun q => ?_) h; exact ⟨he q, fun _ => trivial⟩
theorem budget_mapM_mem {c : Q → Nat} {f : α → Prog Q A β} {k : Nat} (l : List α) (h : ∀ a ∈ l, Budget c (f a) k) :
    Budget c (l.mapM f) (k * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [mapM_cons']
    exact ((h a (by simp)).bind fun b => budget_map (ih fun x hx => h x (by simp [hx])) _).mono
      (by rw [List.length_cons, Nat.mul_succ]; omega)
end MlDsa.Cover
