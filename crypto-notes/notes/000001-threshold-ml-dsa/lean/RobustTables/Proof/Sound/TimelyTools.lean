import RobustTables.Proof.Sound.Paths

/-! # Progress: calls that meet a test on each path -/
noncomputable section
namespace RobustTables.Sound.Timing
open Common Finset Function Classical
variable {Q Q' α β σ τ υ ε : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path from the state `s`, each call meets `P` in the state in which it is made. -/
def Safe (step : (x : Q) → σ → R x → σ → Prop) (P : Q → σ → Prop) : Prog Q R α → σ → Prop
  | .ret _, _ => True
  | .draw l k, s => ∀ b ∈ l.support, Safe step P (k b) s
  | .ask x k, s => P x s ∧ ∀ r u, step x s r u → Safe step P (k r) u
/-- Whatever the answers are, each call meets `G` and the result meets `P`. -/
def Only (G : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only G P (k b)
  | .ask x k => G x ∧ ∀ r, Only G P (k r)

section Safe
variable {step : (x : Q) → σ → R x → σ → Prop} {P : Q → σ → Prop} {s : σ}
theorem safe_pure {a : α} : Safe step P (pure a) s := trivial
theorem safe_bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Safe step P x s) (h' : ∀ a u, Path step x s a u → Safe step P (f a) u) :
    Safe step P (x >>= f) s := by
  induction x generalizing s with
  | ret a => exact h' a s ⟨rfl, rfl⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) fun a u p => h' a u ⟨b, hb, p⟩
  | ask x k ih => exact ⟨h.1, fun r u hs => ih r (h.2 r u hs) fun a w p => h' a w ⟨r, u, hs, p⟩⟩
theorem safe_map {x : Prog Q R α} {f : α → β} (h : Safe step P x s) : Safe step P (f <$> x) s := by
  rw [← bind_pure_comp]; exact safe_bind h fun _ _ _ => trivial
theorem Only.safe {G : Q → Prop} {E : α → Prop} {I : σ → Prop} (keep : ∀ x s r t, step x s r t → I s → I t) (ok : ∀ x s, I s → G x → P x s)
    {x : Prog Q R α} (h : Only G E x) (i : I s) : Safe step P x s := by
  induction x generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b) i
  | ask x k ih => exact ⟨ok _ _ i h.1, fun r u hs => ih r (h.2 r) (keep _ _ _ _ hs i)⟩
theorem Only.path {G : Q → Prop} {E : α → Prop} {x : Prog Q R α} (h : Only G E x) {a t} (p : Path step x s a t) : E a := by
  induction x generalizing s with
  | ret a => exact p.1 ▸ h
  | draw l k ih => obtain ⟨b, -, p⟩ := p; exact ih b (h b) p
  | ask x k ih => obtain ⟨r, u, -, p⟩ := p; exact ih r (h.2 r) p
/-- A served program is safe if the program is safe for a relation that holds all answers of the host. -/
theorem safe_serve {step' : (x : Q') → υ → R' x → υ → Prop} {P' : Q' → υ → Prop} {h : (x : Q') → τ → Prog Q R (R' x × τ)} (abs : τ → σ → υ)
    (ok : ∀ y w u, P' y (abs w u) → Safe step P (h y w) u) (sim : ∀ y w u r u', Path step (h y w) u r u' → step' y (abs w u) r.1 (abs r.2 u'))
    {x : Prog Q' R' α} {w : τ} (hx : Safe step' P' x (abs w s)) : Safe step P (x.serve h w) s := by
  induction x generalizing s w with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hx b hb)
  | ask x k ih => exact safe_bind (x := h x w) (ok _ _ _ hx.1) fun a u p => ih a.1 (hx.2 _ _ (sim _ _ _ _ _ p))
/-- Any program is safe under a host whose answers are safe and keep an invariant. -/
theorem safe_serve_any {h : (x : Q') → τ → Prog Q R (R' x × τ)} {I : σ → Prop} (keep : ∀ x s r t, step x s r t → I s → I t)
    (ok : ∀ y w u, I u → Safe step P (h y w) u) (x : Prog Q' R' α) (w : τ) (i : I s) : Safe step P (x.serve h w) s := by
  induction x generalizing s w with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b w i
  | ask x k ih =>
    exact safe_bind (x := h x w) (ok _ _ _ i) fun a u p =>
      ih a.1 a.2 (Path.keeps (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun x s r t h i => ⟨keep x s r t h i, trivial⟩) p i).1
/-- A flag that holds while all calls have met the test. -/
theorem Safe.flag {step' : (x : Q) → σ × Prop → R x → σ × Prop → Prop} (h : ∀ x s r t, step' x s r t → step x s.1 r t.1 ∧ (s.2 → P x s.1 → t.2))
    {x : Prog Q R α} {s t : σ × Prop} {a} (hx : Safe step P x s.1) (p : Path step' x s a t) (f : s.2) : t.2 := by
  induction x generalizing s with
  | ret a => exact p.2 ▸ f
  | draw l k ih => obtain ⟨b, hb, p⟩ := p; exact ih b (hx b hb) p f
  | ask x k ih => obtain ⟨r, u, hs, p⟩ := p; exact ih r (hx.2 _ _ (h _ _ _ _ hs).1) p ((h _ _ _ _ hs).2 f hx.1)
end Safe

section Only
variable {G : Q → Prop} {E : α → Prop} {E' : β → Prop}
theorem only_pure {a : α} (h : E a) : Only (R := R) G E (pure a) := h
theorem Only.bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Only G E x) (h' : ∀ a, E a → Only G E' (f a)) : Only G E' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.mono {E₂ : α → Prop} {x : Prog Q R α} (h : Only G E x) (h' : ∀ a, E a → E₂ a) : Only G E₂ x := by
  rw [← bind_pure x]; exact h.bind h'
/-- No test on the result. -/
abbrev Calm (G : Q → Prop) (x : Prog Q R α) : Prop := Only G (fun _ => True) x
theorem Only.calm {x : Prog Q R α} (h : Only G E x) : Calm G x := h.mono fun _ _ => trivial
theorem only_bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Calm G x) (h' : ∀ a, Only G E' (f a)) : Only G E' (x >>= f) := h.bind fun a _ => h' a
theorem only_map {x : Prog Q R α} {f : α → β} (h : Only G (fun a => E' (f a)) x) : Only G E' (f <$> x) := by
  rw [← bind_pure_comp]; exact h.bind fun _ e => e
theorem calm_map {x : Prog Q R α} {f : α → β} (h : Calm G x) : Calm G (f <$> x) := only_map h
theorem calm_pure {a : α} : Calm (R := R) G (pure a) := trivial
theorem calm_call {x : Q} (h : G x) : Calm (R := R) G (call x) := ⟨h, fun _ => trivial⟩
theorem calm_sample {l : PMF α} : Calm (R := R) G (sample l) := fun _ => trivial
theorem only_ite {c : Prop} {_ : Decidable c} {x y : Prog Q R α} (h : Only G E x) (h' : Only G E y) : Only G E (if c then x else y) := by split <;> assumption
theorem calm_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Calm G (f i)) : Calm G (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem calm_mapM {f : β → Prog Q R α} (l : List β) (h : ∀ b, Calm G (f b)) : Calm G (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact only_bind (h b) fun _ => only_bind ih fun _ => trivial
theorem calm_forM {f : β → Prog Q R Unit} (l : List β) (h : ∀ b, Calm G (f b)) : Calm G (l.forM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => exact only_bind (x := f b) (h b) fun _ => ih
theorem Only.via {G' : Q' → Prop} {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, G x → Calm G' (h x)) {x : Prog Q R α} (hx : Only G E x) : Only G' E (x.via h) := by
  induction x with
  | ret a => exact hx
  | draw l k ih => exact fun b => ih b (hx b)
  | ask x k ih => exact only_bind (x := h x) (hh x hx.1) fun r => ih r (hx.2 r)

/-! ## Code that may end with an event -/
/-- The same for code that may end with an event, with a test on the values alone. -/
def Work (G : Q → Prop) (E : α → Prop) (x : ExceptT ε (Prog Q R) α) : Prop := Only G (fun r => ∀ a, r = .ok a → E a) x.run
theorem work_pure {a : α} (h : E a) : Work (ε := ε) (R := R) G E (pure a) := fun _ e => by cases e; exact h
theorem work_throw {e : ε} : Work (R := R) G E (throw e : ExceptT ε (Prog Q R) α) := fun _ e => by cases e
theorem work_lift {x : Prog Q R α} (h : Only G E x) : Work (ε := ε) G E (ExceptT.lift x) := only_map (h.mono fun _ h _ e => by cases e; exact h)
theorem Work.bind {x : ExceptT ε (Prog Q R) α} {f : α → ExceptT ε (Prog Q R) β} (h : Work G E x) (h' : ∀ a, E a → Work G E' (f a)) : Work G E' (x >>= f) :=
  Only.bind (f := ExceptT.bindCont f) h fun r hr => by
    cases r with
    | error e => exact fun _ e => by cases e
    | ok a => exact h' a (hr a rfl)
theorem work_bind {x : ExceptT ε (Prog Q R) α} {f : α → ExceptT ε (Prog Q R) β} (h : Work G (fun _ => True) x) (h' : ∀ a, Work G E' (f a)) :
    Work G E' (x >>= f) := h.bind fun a _ => h' a
theorem work_ite {c : Prop} {_ : Decidable c} {x y : ExceptT ε (Prog Q R) α} (h : Work G E x) (h' : Work G E y) : Work G E (if c then x else y) := by
  split <;> assumption
theorem work_forM {f : β → ExceptT ε (Prog Q R) Unit} (l : List β) (h : ∀ b, Work G (fun _ => True) (f b)) : Work G (fun _ => True) (l.forM f) := by
  induction l with
  | nil => exact work_pure trivial
  | cons b l ih => exact work_bind (x := f b) (h b) fun _ => ih
theorem work_mapM {f : β → ExceptT ε (Prog Q R) α} {T : β → α → Prop} (l : List β) (h : ∀ b, Work G (T b) (f b)) :
    Work G (fun v => ∀ a ∈ v, ∃ b ∈ l, T b a) (l.mapM f) := by
  induction l with
  | nil => exact work_pure (by simp)
  | cons b l ih =>
    rw [List.mapM_cons]
    refine (h b).bind fun a ha => ih.bind fun v hv => work_pure fun a' m => ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨b, List.mem_cons_self, ha⟩
    · obtain ⟨b', hb, t⟩ := hv a' m; exact ⟨b', List.mem_cons_of_mem _ hb, t⟩
end Only

end RobustTables.Sound.Timing
