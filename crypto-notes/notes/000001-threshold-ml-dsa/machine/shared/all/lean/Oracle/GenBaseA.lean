import Oracle.Subst
import Oracle.Under
/-! Basic facts on subst, Rets, Asks and Budget. -/
namespace Threshold.LazyTools
open Skel Skel.Prog Skel.Dist Threshold.Orc Classical
variable {Q Q' Q'' A B α β τ : Type}

theorem subst_ask (f : Q → Prog Q' A A) (q : Q) (k : A → Prog Q A α) : subst f (.ask q k) = (f q).bind fun a => subst f (k a) := rfl
theorem subst_coin (f : Q → Prog Q' A A) (d : Dist β) (k : β → Prog Q A α) : subst f (.coin d k) = .coin d fun b => subst f (k b) := rfl
theorem subst_bind (f : Q → Prog Q' A A) (T : Prog Q A α) (g : α → Prog Q A β) :
    subst f (T.bind g) = (subst f T).bind fun a => subst f (g a) := by
  induction T with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, subst, bind_bind, ih]
  | coin d k ih => simp only [Prog.bind, subst, ih]
theorem subst_map (f : Q → Prog Q' A A) (T : Prog Q A α) (g : α → β) : subst f (T.map g) = (subst f T).map g := subst_bind ..
theorem subst_via {C : Type} (f : Q → Prog Q' A A) (impl : τ → C → Prog Q A (B × τ)) (T : Prog C B α) (t : τ) :
    subst f (T.via impl t) = T.via (fun t q => subst f (impl t q)) t := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [via, subst_bind, ih]
  | coin d k ih => simp only [via, subst, ih]
theorem subst_mapM (f : Q → Prog Q' A A) (g : α → Prog Q A β) (l : List α) :
    subst f (l.mapM g) = l.mapM fun a => subst f (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapM_cons', subst_bind, subst_map, ih]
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
theorem Rets.of_supp {σ : Type} {p : α → Prop} {T : Prog Q A α} (h : Rets p T) (st : Step σ Q A) (s : σ) {r : α × σ}
    (hr : (T.run st s).Supp r) : p r.1 := by
  induction T generalizing s with
  | ret a => rw [supp_pure hr]; exact h
  | ask q k ih => obtain ⟨x, _, hr⟩ := supp_bind hr; exact ih x.1 (h x.1) x.2 hr
  | coin d k ih => obtain ⟨b, hb, hr⟩ := supp_bind hr; exact ih b (h b hb) s hr
theorem Rets.E_mono {σ : Type} {p : α → Prop} {T : Prog Q A α} (h : Rets p T) (st : Step σ Q A) (s : σ) {f g : α × σ → Rat}
    (hf : ∀ r, p r.1 → f r ≤ g r) : (T.run st s).E f ≤ (T.run st s).E g := E_mono_supp fun r hr => hf r (h.of_supp st s hr)
theorem Rets.under_supp {p : α → Prop} {T : Prog Q A α} (h : Rets p T) {O : Q → A} {a : α} (ha : (under O T).Supp a) : p a := by
  obtain ⟨r, hr, rfl⟩ := supp_map ha; exact h.of_supp _ _ hr

/-! ### Asks -/
theorem asks_fail (p : Q → Prop) : Asks p (Prog.fail : Prog Q A α) := fun b => b.elim
theorem asks_bind {p : Q → Prop} {T : Prog Q A α} {f : α → Prog Q A β} (h : Asks p T) (hf : ∀ a, Asks p (f a)) :
    Asks p (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem asks_map {p : Q → Prop} {T : Prog Q A α} (h : Asks p T) (f : α → β) : Asks p (T.map f) := asks_bind h fun _ => trivial
theorem asks_mapM {p : Q → Prop} {f : α → Prog Q A β} (l : List α) (h : ∀ a ∈ l, Asks p (f a)) : Asks p (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [mapM_cons']; exact asks_bind (h a (by simp)) fun b => asks_map (ih fun c hc => h c (by simp [hc])) _
theorem asks_askAll {p : Q → Prop} (l : List Q) (h : ∀ q ∈ l, p q) : Asks p (Vecs.askAll l : Prog Q A _) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a (by simp), fun y => asks_map (ih fun c hc => h c (by simp [hc])) _⟩
/-! ### Budget -/
theorem budget_subst {c : Q → Nat} {c' : Q' → Nat} {f : Q → Prog Q' A A} (hf : ∀ q, Budget c' (f q) (c q)) {T : Prog Q A α}
    {n : Nat} (h : Budget c T n) : Budget c' (subst f T) n := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => have := h.1; exact ((hf q).bind fun a => ih a (h.2 a)).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_mapM_mem {c : Q → Nat} {f : α → Prog Q A β} {k : Nat} (l : List α) (h : ∀ a ∈ l, Budget c (f a) k) :
    Budget c (l.mapM f) (k * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [mapM_cons']
    exact ((h a (by simp)).bind fun b => budget_map (ih fun x hx => h x (by simp [hx])) _).mono
      (by rw [List.length_cons, Nat.mul_succ]; omega)
end Threshold.LazyTools
