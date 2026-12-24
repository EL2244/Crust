import Common.Oracle
/-! # The results that a program can reach, on any draws and answers -/
namespace Glaze.Game.Joined.Counted
open Common
variable {Q Q' Q'' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-- Some path returns `a`. -/
def Reach (a : α) : Prog Q R α → Prop
  | .ret b => b = a
  | .draw _ k => ∃ b, Reach a (k b)
  | .ask _ k => ∃ r, Reach a (k r)
theorem leaves_iff {P : α → Prop} {p : Prog Q R α} : Leaves P p ↔ ∀ a, Reach a p → P a := by
  induction p with
  | ret b => exact ⟨fun h _ e => e ▸ h, fun h => h b rfl⟩
  | draw l k ih => exact ⟨fun h a ⟨b, r⟩ => (ih b).1 (h b) a r, fun h b => (ih b).2 fun a r => h a ⟨b, r⟩⟩
  | ask x k ih => exact ⟨fun h a ⟨b, r⟩ => (ih b).1 (h b) a r, fun h b => (ih b).2 fun a r => h a ⟨b, r⟩⟩
theorem reach_pure {a b : α} : Reach a (pure b : Prog Q R α) ↔ b = a := .rfl
theorem reach_bind {b : β} {p : Prog Q R α} {f : α → Prog Q R β} : Reach b (p >>= f) ↔ ∃ a, Reach a p ∧ Reach b (f a) := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => (show a = _ from e) ▸ h⟩
  | draw l k ih => exact ⟨fun ⟨c, h⟩ => have ⟨a, u, v⟩ := (ih c).1 h; ⟨a, ⟨c, u⟩, v⟩, fun ⟨a, ⟨c, u⟩, v⟩ => ⟨c, (ih c).2 ⟨a, u, v⟩⟩⟩
  | ask x k ih => exact ⟨fun ⟨c, h⟩ => have ⟨a, u, v⟩ := (ih c).1 h; ⟨a, ⟨c, u⟩, v⟩, fun ⟨a, ⟨c, u⟩, v⟩ => ⟨c, (ih c).2 ⟨a, u, v⟩⟩⟩
theorem reach_map {b : β} {p : Prog Q R α} {f : α → β} : Reach b (f <$> p) ↔ ∃ a, Reach a p ∧ f a = b := reach_bind (f := fun a => pure (f a))
/-- A path of the program under the host `h`. -/
def Via (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (a : α) (s' : σ) : Prop := Reach (a, s') (p.serve h s)
variable {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s s' : σ}
theorem via_pure {a b : α} : Via h (pure b) s a s' ↔ b = a ∧ s = s' := Prod.mk.injEq .. ▸ .rfl
theorem via_ask {x} {k : R x → Prog Q R α} {a} : Via h (.ask x k) s a s' ↔ ∃ r t, Reach (r, t) (h x s) ∧ Via h (k r) t a s' :=
  reach_bind.trans ⟨fun ⟨r, u⟩ => ⟨r.1, r.2, u⟩, fun ⟨r, t, u⟩ => ⟨(r, t), u⟩⟩
theorem via_call {x r} : Via h (call x) s r s' ↔ Reach (r, s') (h x s) :=
  via_ask.trans ⟨fun ⟨_, _, u, v⟩ => by obtain ⟨rfl, rfl⟩ := via_pure.1 v; exact u, fun u => ⟨_, _, u, rfl⟩⟩
theorem via_sample {l : PMF α} {a} (u : Via h (sample l) s a s') : s = s' := have ⟨_, v⟩ := u; (via_pure.1 v).2
theorem via_bind {b : β} {p : Prog Q R α} {f : α → Prog Q R β} : Via h (p >>= f) s b s' ↔ ∃ a t, Via h p s a t ∧ Via h (f a) t b s' := by
  induction p generalizing s with
  | ret a => exact ⟨fun u => ⟨a, s, rfl, u⟩, fun ⟨_, _, e, u⟩ => by obtain ⟨rfl, rfl⟩ := via_pure.1 e; exact u⟩
  | draw l k ih => exact ⟨fun ⟨c, u⟩ => have ⟨a, t, v, w⟩ := (ih c).1 u; ⟨a, t, ⟨c, v⟩, w⟩, fun ⟨a, t, ⟨c, v⟩, w⟩ => ⟨c, (ih c).2 ⟨a, t, v, w⟩⟩⟩
  | ask x k ih =>
    refine via_ask.trans ⟨fun ⟨r, t, u, v⟩ => ?_, fun ⟨a, t, v, w⟩ => ?_⟩
    · obtain ⟨a, t', v, w⟩ := (ih r).1 v
      exact ⟨a, t', via_ask.2 ⟨r, t, u, v⟩, w⟩
    · obtain ⟨r, t', u, v⟩ := via_ask.1 v
      exact ⟨r, t', u, (ih r).2 ⟨a, t, v, w⟩⟩
theorem via_map {b : β} {p : Prog Q R α} {f : α → β} : Via h (f <$> p) s b s' ↔ ∃ a, Via h p s a s' ∧ f a = b :=
  (via_bind (f := fun a => pure (f a))).trans ⟨fun ⟨a, _, u, v⟩ => by obtain ⟨e, rfl⟩ := via_pure.1 v; exact ⟨a, u, e⟩, fun ⟨a, u, e⟩ => ⟨a, _, u, via_pure.2 ⟨e, rfl⟩⟩⟩
/-- Two hosts as one. -/
def both (g : (x : Q) → τ → Prog Q' R' (R x × τ)) (h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)) (x : Q) (u : τ × σ) : Prog Q'' R'' (R x × τ × σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2
theorem via_both {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {h : (x : Q') → σ → Prog Q'' R'' (R' x × σ)} {p : Prog Q R α} {t t' s s' a} (u : Via h (p.serve g t) s (a, t') s') :
    Via (both g h) p (t, s) a (t', s') := by
  induction p generalizing t s with
  | ret b => obtain ⟨⟨⟩, rfl⟩ := via_pure.1 u; rfl
  | draw l k ih => exact have ⟨c, v⟩ := u; ⟨c, ih c v⟩
  | ask x k ih =>
    obtain ⟨r, s₁, v, w⟩ := (via_bind (p := g x t)).1 u
    exact via_ask.2 ⟨r.1, (r.2, s₁), reach_map.2 ⟨(r, s₁), v, rfl⟩, ih _ w⟩
/-- All calls meet `ok`, and the result meets `P`. -/
def Calm (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Calm ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Calm ok P (k r)
variable {ok : Q → Prop} {P : α → Prop} {P' : β → Prop}
theorem Calm.bind {p : Prog Q R α} {f : α → Prog Q R β} (u : Calm ok P p) (v : ∀ a, P a → Calm ok P' (f a)) : Calm ok P' (p >>= f) := by
  induction p with
  | ret a => exact v a u
  | draw l k ih => exact fun b => ih b (u b)
  | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem Calm.each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (u : ∀ i, Calm ok (P i) (f i)) : Calm ok (fun v => ∀ i, P i (v i)) (Common.each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (u 0).bind fun a ha => (ih fun i => u i.succ).bind fun v hv => fun i => Fin.cases ha (fun i => hv i) i
theorem Calm.ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} (u : c → Calm ok P p) (v : ¬ c → Calm ok P p') : Calm ok P (if c then p else p') := by
  split_ifs with e; exacts [u e, v e]
/-- A relation on states that calm calls keep holds along a calm program. -/
theorem Calm.via {E : σ → σ → Prop} (refl : ∀ s, E s s) (trans : ∀ {s t u}, E s t → E t u → E s u) (one : ∀ x s r t, ok x → Reach (r, t) (h x s) → E s t)
    {p : Prog Q R α} (u : Calm ok P p) {a} (v : Via h p s a s') : P a ∧ E s s' := by
  induction p generalizing s with
  | ret b => obtain ⟨rfl, rfl⟩ := via_pure.1 v; exact ⟨u, refl _⟩
  | draw l k ih => exact have ⟨c, w⟩ := v; ih c (u c) w
  | ask x k ih =>
    obtain ⟨r, t, w, v⟩ := via_ask.1 v
    exact (ih r (u.2 r) v).imp_right (trans (one x s r t u.1 w))
theorem calm_all (p : Prog Q R α) : Calm (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
/-- Each value of a family comes from a path of its member, between two states on the way. -/
theorem via_each {E : σ → σ → Prop} (refl : ∀ s, E s s) (trans : ∀ {s t u}, E s t → E t u → E s u) {n : ℕ} {f : Fin n → Prog Q R α} (one : ∀ i s a t, Via h (f i) s a t → E s t)
    {v} (u : Via h (each n f) s v s') : E s s' ∧ ∀ i, ∃ t t', E s t' ∧ Via h (f i) t (v i) t' := by
  induction n generalizing s s' with
  | zero => exact ⟨(via_pure.1 u).2 ▸ refl _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, t, u₁, u⟩ := via_bind.1 u
    obtain ⟨w, t', u₂, u⟩ := via_bind.1 u
    obtain ⟨rfl, rfl⟩ := via_pure.1 u
    have e := one 0 _ _ _ u₁
    obtain ⟨e', all⟩ := ih (fun i => one i.succ) u₂
    exact ⟨trans e e', Fin.cases ⟨s, t, e, u₁⟩ fun i => have ⟨x, y, c, d⟩ := all i; ⟨x, y, trans e c, d⟩⟩

end Glaze.Game.Joined.Counted
