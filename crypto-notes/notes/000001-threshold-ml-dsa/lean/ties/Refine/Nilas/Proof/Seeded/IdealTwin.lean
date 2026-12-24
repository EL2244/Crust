import Refine.Nilas.Proof.Seeded.Plan
/-! # Two programs on one lazy table that give related results -/
noncomputable section
namespace Refine.Nilas.Seeded.Ideal
open Common Common.Hop Classical Function
variable {Z Q Q' Q'' G α β γ α' β' σ τ σ' τ' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {RG : G → Type} {ν : (z : Z) → PMF (V z)}

theorem serve_bind' (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p.bind f).serve h s = (p.serve h s).bind fun r => (f r.1).serve h r.2 := Law.serve_bind p f s
variable (ν) in
/-- From each table, the two programs give related results and equal tables. -/
def Twin (Rel : α → β → Prop) (p : Prog Z V α) (q : Prog Z V β) : Prop :=
  ∀ T, Coupled (fun x y => Rel x.1 y.1 ∧ x.2 = y.2) 1 0 (lazyT ν p T) (lazyT ν q T)
namespace Twin
variable {Rel : α → β → Prop} {p : Prog Z V α} {q : Prog Z V β}
theorem ret {a : α} {b : β} (h : Rel a b) : Twin ν Rel (.ret a) (.ret b) := fun _ => Coupled.pure ⟨h, rfl⟩
theorem mono {Rel' : α → β → Prop} (h : Twin ν Rel p q) (m : ∀ a b, Rel a b → Rel' a b) : Twin ν Rel' p q := fun T =>
  (h T).mono (fun _ _ r => ⟨m _ _ r.1, r.2⟩) le_rfl le_rfl
theorem bind {Rel' : α' → β' → Prop} {f : α → Prog Z V α'} {f' : β → Prog Z V β'} (h : Twin ν Rel p q)
    (k : ∀ a b, Rel a b → Twin ν Rel' (f a) (f' b)) : Twin ν Rel' (p.bind f) (q.bind f') := fun T => by
  have := (h T).bind (Rel₂ := fun x y => Rel' x.1 y.1 ∧ x.2 = y.2) (k₂ := 1) (ε₂ := 0)
    (f := fun r => lazyT ν (f r.1) r.2) (f' := fun r => lazyT ν (f' r.1) r.2) fun x y r => by
      have := k _ _ r.1 x.2
      rwa [show lazyT ν (f' y.1) x.2 = lazyT ν (f' y.1) y.2 by rw [r.2]] at this
  rw [one_mul, add_zero] at this
  exact (lazyT_bind p f T).symm ▸ (lazyT_bind q f' T).symm ▸ this
theorem draw (P : PMF γ) {k : γ → Prog Z V α} {k' : γ → Prog Z V β} (h : ∀ b ∈ P.support, Twin ν Rel (k b) (k' b)) :
    Twin ν Rel (.draw P k) (.draw P k') := fun T => by
  have c : Coupled (fun a b => a = b ∧ a ∈ P.support) 1 0 P P := fun F F' _ hF => by
    simpa using mean_mono P fun a ha => hF a a ⟨rfl, ha⟩
  have := c.bind (Rel₂ := fun x y => Rel x.1 y.1 ∧ x.2 = y.2) (k₂ := 1) (ε₂ := 0) (f := fun b => lazyT ν (k b) T)
    (f' := fun b => lazyT ν (k' b) T) fun a b e => by obtain ⟨rfl, ha⟩ := e; exact h a ha T
  rwa [one_mul, add_zero] at this
theorem ask (z : Z) {k : V z → Prog Z V α} {k' : V z → Prog Z V β} (h : ∀ v, Twin ν Rel (k v) (k' v)) :
    Twin ν Rel (.ask z k) (.ask z k') := fun T => by
  simp only [lazyT]
  cases T z with
  | some v => exact h v T
  | none =>
    have := (Coupled.refl (ν z)).bind (Rel₂ := fun x y => Rel x.1 y.1 ∧ x.2 = y.2) (k₂ := 1) (ε₂ := 0)
      (f := fun v => lazyT ν (k v) (update T z (some v))) (f' := fun v => lazyT ν (k' v) (update T z (some v)))
      fun a b e => by subst e; exact h a _
    rwa [one_mul, add_zero] at this
theorem trans {Rel' : β → γ → Prop} {r : Prog Z V γ} (h : Twin ν Rel p q) (h' : Twin ν Rel' q r) :
    Twin ν (fun a c => ∃ b, Rel a b ∧ Rel' b c) p r := fun T => by
  have := (h T).trans (h' T)
  rw [one_mul, mul_zero, add_zero] at this
  exact this.mono (fun _ _ ⟨b, e, e'⟩ => ⟨⟨b.1, e.1, e'.1⟩, e.2.trans e'.2⟩) le_rfl le_rfl
/-- A program may give way to one with the same law. -/
theorem left {p' : Prog Z V α} (e : ∀ T, lazyT ν p T = lazyT ν p' T) (h : Twin ν Rel p' q) : Twin ν Rel p q :=
  fun T => e T ▸ h T
theorem right {q' : Prog Z V β} (e : ∀ T, lazyT ν q T = lazyT ν q' T) (h : Twin ν Rel p q') : Twin ν Rel p q :=
  fun T => e T ▸ h T
/-- One program under two stacks of hosts, with a budget. -/
theorem run {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k : (y : Q') → τ → Prog Z V (R' y × τ)}
    {h' : (x : Q) → σ' → Prog Q'' R'' (R x × σ')} {k' : (y : Q'') → τ' → Prog Z V (R'' y × τ')}
    {Inv : ℕ → σ → τ → σ' → τ' → Prop} {c : Q → ℕ}
    (step : ∀ x m s t s' t', c x ≤ m → Inv m s t s' t' →
      Twin ν (fun r r' => r.1.1 = r'.1.1 ∧ Inv (m - c x) r.1.2 r.2 r'.1.2 r'.2) ((h x s).serve k t) ((h' x s').serve k' t'))
    {p : Prog Q R α} {m : ℕ} (hp : p.Spent c m) {s t s' t'} (hs : Inv m s t s' t') :
    Twin ν (fun r r' => r.1.1 = r'.1.1 ∧ ∃ m, Inv m r.1.2 r.2 r'.1.2 r'.2) ((p.serve h s).serve k t) ((p.serve h' s').serve k' t') := by
  induction p generalizing m s t s' t' with
  | ret a => exact ret ⟨rfl, m, hs⟩
  | draw P f ih => exact draw P fun b _ => ih b (hp b) hs
  | ask x f ih =>
    simp only [Prog.serve, serve_bind']
    refine (step x m s t s' t' hp.1 hs).bind fun r r' e => ?_
    have := ih r.1.1 (hp.2 r.1.1) e.2
    rwa [show f r.1.1 = f r'.1.1 by rw [e.1]] at this ⊢
end Twin

/-- A program on fixed tables is one draw. -/
theorem lazyT_fixed {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) (k : (y : Q') → τ → Prog Z V (R' y × τ))
    (p : Prog Z' V' α) (f : α × τ → Prog Z V β) (t : τ) (T : Tab V) :
    lazyT ν (((p.via fun z => pure (g z)).serve k t).bind f) T = lazyT ν (.draw (fixed g p) fun a => f (a, t)) T := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => lazyT ν (f (a, t)) T).symm
  | draw P u ih =>
    show P.bind _ = (P.bind _).bind _
    rw [PMF.bind_bind]; exact congrArg _ (funext fun b => ih b)
  | ask z u ih => exact ih (g z)
/-- The host with no private cells beside it. -/
def alone (k : (y : Q') → τ → Prog Z V (R' y × τ)) : (y : Q' ⊕ Empty) → τ → Prog Z V (Two R' Nothing y × τ)
  | .inl y, t => k y t
  | .inr e, _ => e.elim
theorem serve_keeps_empty (μ : (e : Empty) → PMF (Nothing e)) (k : (y : Q') → τ → Prog Z V (R' y × τ))
    (p : Prog (Q' ⊕ Empty) (Two R' Nothing) α) (T) (t : τ) :
    (Prod.fst <$> p.serve (keeps μ) T).serve k t = p.serve (alone k) t := by
  induction p generalizing T t with
  | ret a => rfl
  | draw P u ih => exact congrArg _ (funext fun b => ih b T t)
  | ask y u ih =>
    rcases y with y | e
    · exact congrArg (k y t).bind (funext fun r => ih r.1 T r.2)
    · exact e.elim
/-- The host below as draws, beside the private cells. -/
def outer (H : (x : G) → σ → PMF (RG x × σ)) : (y : G ⊕ Z) → σ → Prog Z V (Two RG V y × σ)
  | .inl x, s => .draw (H x s) .ret
  | .inr z, s => .ask z fun v => .ret (v, s)
theorem aside_law (H : (x : G) → σ → PMF (RG x × σ)) (q : Prog (G ⊕ Z) (Two RG V) α) (T : Tab V) (s : σ) :
    lawWith H (Prod.fst <$> q.serve (keeps ν) T) s = lazy ν (q.serve (outer H) s) T := by
  induction q generalizing T s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T s)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg (H g s).bind (funext fun r => ih r.1 T r.2)
    · cases e : T z with
      | some v =>
        refine Eq.trans ?_ ((ih v T s).trans (lazy_ask_some (fun v : V z => Prog.serve (Q := G ⊕ Z) (outer H) (k v) s) e).symm)
        simp only [Prog.serve, keeps, e]; rfl
      | none =>
        refine Eq.trans ?_ (lazy_ask_none (fun v : V z => Prog.serve (Q := G ⊕ Z) (outer H) (k v) s) e).symm
        simp only [Prog.serve, keeps, e]
        exact congrArg (ν z).bind (funext fun v => ih v _ s)

/-! ## Names -/
def Has (l : List (ℕ × Dig)) (k : ℕ) : Prop := ∃ e ∈ l, e.1 = k
theorem Has.ext {l l' : List (ℕ × Dig)} {k : ℕ} (h : Has l k) (e : l <+: l') : Has l' k :=
  let ⟨x, hx, q⟩ := h; ⟨x, e.subset hx, q⟩
theorem nameOf_ext {l l' : List (ℕ × Dig)} {k : ℕ} (h : Has l k) (e : l <+: l') : nameOf l' k = nameOf l k := by
  obtain ⟨t, rfl⟩ := e
  obtain ⟨x, hx, q⟩ := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true q⟩ : (l.find? (·.1 = k)).isSome)
  simp only [nameOf, List.find?_append, hy, Option.some_or]
/-- What `named` gives. -/
def Named (k : ℕ) (l : List (ℕ × Dig)) (r : Dig × List (ℕ × Dig)) : Prop :=
  l <+: r.2 ∧ Has r.2 k ∧ r.1 = nameOf r.2 k ∧ ∀ j, Has r.2 j → Has l j ∨ j = k
theorem named_has {k : ℕ} {l : List (ℕ × Dig)} (h : Has l k) : (named k l : Prog Q R _) = .ret (nameOf l k, l) := by
  obtain ⟨x, hx, q⟩ := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true q⟩ : (l.find? (·.1 = k)).isSome)
  simp only [named, nameOf, hy]; rfl
theorem serve_named (h : (y : Q) → τ → Prog Q' R' (R y × τ)) (k : ℕ) (l : List (ℕ × Dig)) (f : _ → Prog Q R α) (t : τ) :
    (Prog.bind (named k l) f).serve h t = Prog.bind (named k l) fun r => (f r).serve h t := by
  unfold named; split <;> rfl
theorem Twin.named {Rel : α → β → Prop} (k : ℕ) (l : List (ℕ × Dig)) {f : _ → Prog Z V α} {f' : _ → Prog Z V β}
    (h : ∀ r, Named k l r → Twin ν Rel (f r) (f' r)) : Twin ν Rel (Prog.bind (named k l) f) (Prog.bind (named k l) f') := by
  by_cases c : Has l k
  · rw [named_has c]; exact h _ ⟨List.prefix_rfl, c, rfl, fun _ => .inl⟩
  · have e : l.find? (·.1 = k) = none := List.find?_eq_none.2 fun x hx q => c ⟨x, hx, of_decide_eq_true q⟩
    simp only [Seeded.named, e]
    refine Twin.draw _ fun n _ => h (n, l ++ [(k, n)]) ⟨List.prefix_append _ _, ⟨(k, n), by simp, rfl⟩, ?_, fun j ⟨x, hx, q⟩ => ?_⟩
    · simp [nameOf, List.find?_append, e]
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl ⟨x, hx, q⟩
      · rw [List.mem_singleton.1 hx] at q; exact .inr q.symm
end Refine.Nilas.Seeded.Ideal
