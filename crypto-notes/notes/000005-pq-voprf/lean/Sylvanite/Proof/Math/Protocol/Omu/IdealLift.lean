import Sylvanite.Proof.Math.Oracle.HiddenDefs
/-! Comparing a law with a run against the hidden table, up to the flag. -/
open ENNReal
namespace Sylvanite.Hidden
variable {J : Type} {M : J → Type} [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)]
  [∀ j, Nonempty (M j)] (ω : ∀ j, M j) {α β α' β' : Type}

abbrev MB (M : J → Type) := Comp (BQ M) BR

theorem bad_persists (c : MB M β) (s : BS M) (h : s.bad) :
    ∀ o ∈ (c.run (hb ω) s).support, o.2.bad := by
  refine Comp.run_inv _ (fun s : BS M => s.bad) ?_ c s h
  rintro (A | ⟨φ, w⟩) s hs o ho <;> simp only [hb, PMF.support_pure, Set.mem_singleton_iff] at ho <;>
    subst ho
  · exact hs
  · dsimp only; split_ifs
    · exact Or.inl hs
    · exact hs

/-- Every outcome without the flag satisfies `P`. -/
def Tri (c : MB M β) (s : BS M) (P : β → Part M → Prop) : Prop :=
  ∀ o ∈ (c.run (hb ω) s).support, ¬ o.2.bad → P o.1 o.2.ρ

variable {ω}
theorem Tri.pure {b : β} {s : BS M} {P : β → Part M → Prop} (h : P b s.ρ) :
    Tri ω (pure b) s P := by
  intro o ho _; simp at ho; subst ho; exact h

theorem Tri.bind {c : MB M β} {k : β → MB M β'} {s : BS M} {P : β → Part M → Prop}
    {Q : β' → Part M → Prop} (h : Tri ω c s P)
    (hk : ∀ b s', P b s'.ρ → Tri ω (k b) s' Q) : Tri ω (c >>= k) s Q := by
  intro o ho hb'
  simp only [Comp.run_bind, PMF.support_bind, Set.mem_iUnion] at ho
  obtain ⟨m, hm, ho⟩ := ho
  exact hk m.1 m.2 (h m hm fun b => hb' (bad_persists ω _ _ b o ho)) o ho hb'

theorem Tri.mono {c : MB M β} {s : BS M} {P Q : β → Part M → Prop} (h : Tri ω c s P)
    (hPQ : ∀ b ρ, P b ρ → Q b ρ) : Tri ω c s Q := fun o ho hb' => hPQ _ _ (h o ho hb')

theorem Tri.reveal (A : Set J) (s : BS M) :
    Tri ω (Comp.ask (Q := BQ M) (R := BR) (.reveal A)) s
      fun r ρ => r = show_ s.ρ ω A ∧ ρ = show_ s.ρ ω A := by
  intro o ho _; simp [hb] at ho; subst ho; exact ⟨rfl, rfl⟩

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] in
theorem show_empty (ρ : Part M) (ω : ∀ j, M j) : show_ ρ ω ∅ = ρ := by funext j; simp [show_]

theorem Tri.peek (s : BS M) :
    Tri ω (Comp.ask (Q := BQ M) (R := BR) (.reveal ∅)) s fun r ρ => r = s.ρ ∧ ρ = s.ρ := by
  simpa only [show_empty] using Tri.reveal (ω := ω) ∅ s

theorem Tri.bet {φ : (∀ j, M j) → Prop} {w : ℝ≥0∞} {s : BS M} (h : Valid s.ρ φ w) :
    Tri ω (Comp.ask (Q := BQ M) (R := BR) (.bet φ w)) s fun _ ρ => ρ = s.ρ ∧ ¬ φ ω := by
  intro o ho hb'; simp [hb, h] at ho; subst ho; exact ⟨rfl, fun e => hb' (Or.inr e)⟩

variable (ω) in
/-- `p` is matched by the run of `c`, outcomes being related by `Q` unless the flag is raised. -/
def Lift (p : PMF α) (c : MB M β) (s : BS M) (Q : α → β → Part M → Prop) : Prop :=
  ∀ (f : α → ℝ≥0∞) (g : β × BS M → ℝ≥0∞), (∀ a, f a ≤ 1) → (∀ o, o.2.bad → 1 ≤ g o) →
    (∀ a o, ¬ o.2.bad → Q a o.1 o.2.ρ → f a ≤ g o) → Ex p f ≤ Ex (c.run (hb ω) s) g

theorem one_le_of_bad {c : MB M β} {s : BS M} (h : s.bad) {g : β × BS M → ℝ≥0∞}
    (hg : ∀ o, o.2.bad → 1 ≤ g o) : 1 ≤ Ex (c.run (hb ω) s) g :=
  (ex_const _ 1).ge.trans (ex_mono _ fun o ho => hg o (bad_persists ω c s h o ho))

theorem Lift.pure {a : α} {b : β} {s : BS M} {Q : α → β → Part M → Prop} (h : Q a b s.ρ) :
    Lift ω (PMF.pure a) (pure b) s Q := by
  intro f g hf hg hQ
  simp only [Comp.pure_def, Comp.run_pure, ex_pure]
  by_cases hb' : s.bad
  · exact (hf a).trans (hg _ hb')
  · exact hQ a (b, s) hb' h

theorem Lift.bind {p : PMF α} {c : MB M β} {s : BS M} {Q : α → β → Part M → Prop}
    {k : α → PMF α'} {k' : β → MB M β'} {Q' : α' → β' → Part M → Prop} (h : Lift ω p c s Q)
    (hk : ∀ a b s', Q a b s'.ρ → Lift ω (k a) (k' b) s' Q') :
    Lift ω (p.bind k) (c >>= k') s Q' := by
  intro f g hf hg hQ
  rw [ex_bind, Comp.run_bind, ex_bind]
  exact h _ _ (fun a => ex_le_of_le _ fun a _ => hf a) (fun o ho => one_le_of_bad ho hg)
    fun a o _ hq => hk a o.1 o.2 hq f g hf hg hQ

theorem Lift.right {p : PMF α} {c : MB M β} {s : BS M} {P : β → Part M → Prop}
    {k' : β → MB M β'} {Q' : α → β' → Part M → Prop} (h : Tri ω c s P)
    (hk : ∀ b s', P b s'.ρ → Lift ω p (k' b) s' Q') : Lift ω p (c >>= k') s Q' := by
  intro f g hf hg hQ
  rw [Comp.run_bind, ex_bind]
  refine (ex_const (c.run (hb ω) s) _).ge.trans (ex_mono _ fun o ho => ?_)
  by_cases hb' : o.2.bad
  · exact (ex_le_of_le _ fun a _ => hf a).trans (one_le_of_bad hb' hg)
  · exact hk o.1 o.2 (h o ho hb') f g hf hg hQ

theorem Lift.of_tri {a : α} {c : MB M β} {s : BS M} {Q : α → β → Part M → Prop}
    (h : Tri ω c s (Q a)) : Lift ω (PMF.pure a) c s Q := by
  have := Lift.right (p := PMF.pure a) (k' := Comp.pure) (Q' := Q) h fun b s' hq => Lift.pure hq
  rwa [Comp.bind_pure'] at this

theorem Lift.coin (p : PMF α) (s : BS M) :
    Lift ω p (Comp.coin p) s fun a b ρ => a = b ∧ ρ = s.ρ ∧ a ∈ p.support := by
  intro f g hf hg hQ
  rw [Comp.run_coin, ex_map]
  refine ex_mono _ fun a ha => ?_
  by_cases hb' : s.bad
  · exact (hf a).trans (hg _ hb')
  · exact hQ a (a, s) hb' ⟨rfl, rfl, ha⟩

theorem Lift.mono {p : PMF α} {c : MB M β} {s : BS M} {Q Q' : α → β → Part M → Prop}
    (h : Lift ω p c s Q) (hQ : ∀ a b ρ, Q a b ρ → Q' a b ρ) : Lift ω p c s Q' :=
  fun f g hf hg h' => h f g hf hg fun a o hb' hq => h' a o hb' (hQ _ _ _ hq)

theorem Lift.map {p : PMF α} {c : MB M β} {s : BS M} {Q : α' → β' → Part M → Prop}
    {u : α → α'} {v : β → β'} (h : Lift ω p c s fun a b ρ => Q (u a) (v b) ρ) :
    Lift ω (p.map u) (v <$> c) s Q :=
  Lift.bind (k := fun a => PMF.pure (u a)) (k' := fun b => Comp.pure (v b)) h
    fun _ _ _ hq => Lift.pure hq

theorem Lift.map_coin {p : PMF α} {p' : PMF β} {s : BS M} {Q : α' → β' → Part M → Prop}
    {u : α → α'} {v : β → β'} (h : Lift ω p (Comp.coin p') s fun a b ρ => Q (u a) (v b) ρ) :
    Lift ω (p.map u) (Comp.coin (p'.map v)) s Q := by
  intro f g hf hg hQ
  have := Lift.map h f g hf hg hQ
  simpa [PMF.map_comp, Function.comp_def] using this

/-- Two images of one coin. -/
theorem Lift.coin_map {γ : Type} (p : PMF γ) (s : BS M) (u : γ → α) (v : γ → β)
    {Q : α → β → Part M → Prop} (h : ∀ x ∈ p.support, Q (u x) (v x) s.ρ) :
    Lift ω (p.map u) (Comp.coin (p.map v)) s Q := by
  intro f g hf hg hQ
  rw [Comp.run_coin, ex_map, ex_map, ex_map]
  refine ex_mono _ fun a ha => ?_
  by_cases hb' : s.bad
  · exact (hf _).trans (hg _ hb')
  · exact hQ _ (v a, s) hb' (h a ha)

/-- A relation that every query preserves, with equal answers, holds along a whole program. -/
theorem Lift.run {Q : Type} {R : Q → Type} {σ τ : Type} {h : ∀ q, σ → PMF (R q × σ)}
    {h' : ∀ q, τ → MB M (R q × τ)} {I : σ → τ → Part M → Prop}
    (step : ∀ q σ t s, I σ t s.ρ → Lift ω (h q σ) (h' q t) s
      fun a b ρ => a.1 = b.1 ∧ I a.2 b.2 ρ)
    (c : Comp Q R α) (x : σ) (t : τ) (s : BS M) (hI : I x t s.ρ) :
    Lift ω (c.run h x) (c.sim h' t) s fun a b ρ => a.1 = b.1 ∧ I a.2 b.2 ρ := by
  induction c generalizing x t s with
  | pure a => exact Lift.pure ⟨rfl, hI⟩
  | query q k ih =>
    refine (step q x t s hI).bind ?_
    rintro ⟨r, x'⟩ ⟨r', t'⟩ s' ⟨rfl, hI'⟩
    exact ih _ _ _ _ hI'
  | sample p k ih =>
    refine Lift.bind (c := Comp.coin p) (k' := fun b => (k b).sim h' t) (Lift.coin p s) ?_
    rintro a _ s' ⟨rfl, e, -⟩
    exact ih _ _ _ _ (e ▸ hI)

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] in
theorem Cons.show_ {ρ : Part M} (h : Cons ρ ω) (A : Set J) : Cons (show_ ρ ω A) ω := by
  intro j v e; unfold Hidden.show_ at e; split_ifs at e
  · exact Option.some.inj e
  · exact h j v e

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] in
theorem Cons.fill_self {ρ : Part M} (h : Cons ρ ω) : fill ρ ω = ω := by
  funext j; unfold fill; cases e : ρ j
  · rfl
  · exact (h j _ e).symm

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] in
theorem Cons.fill_of {ρ : Part M} (h : Cons ρ ω) (ω' : ∀ j, M j) {j : J} (hj : ρ j ≠ none) :
    fill ρ ω' j = ω j := by
  unfold fill; cases e : ρ j
  · exact absurd e hj
  · exact (h j _ e).symm

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] in
theorem show_ne_none {ρ : Part M} {A : Set J} {j : J} :
    show_ ρ ω A j ≠ none ↔ j ∈ A ∨ ρ j ≠ none := by
  unfold Hidden.show_; split_ifs with h <;> simp [h]

end Sylvanite.Hidden
