import Refine.Nilas.Proof.Game.Top
/-! # Reads of a private table, early and late

A table holds one permutation for each lot, drawn when it is first read. A read that nothing uses changes no value, and a
first read is a fresh draw. -/
noncomputable section
namespace Refine.Nilas.Code
open Common Classical Function
open scoped ENNReal

theorem lawWith_bind {Q σ α β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β)
    (s : σ) : lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  show lawWith h (p.bind f) s = _
  induction p generalizing s with
  | ret a => rw [lawWith, PMF.pure_bind]; rfl
  | draw p k ih => simp only [Prog.bind, lawWith, PMF.bind_bind, ih]
  | ask x k ih => simp only [Prog.bind, lawWith, PMF.bind_bind, ih]
theorem lawWith_leaves {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {P : α → Prop} {p : Prog Q R α}
    (l : Leaves P p) (s : σ) : ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [lawWith, PMF.mem_support_pure_iff] at hr; exact hr ▸ l
  | draw p k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (l b) s r hb
  | ask x k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (l b.1) b.2 r hb
theorem coupled_supp {α β : Type} {R : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) :
    Coupled (fun a b => R a b ∧ a ∈ p.support ∧ b ∈ q.support) 1 0 p q := fun F F' h1 h => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ q.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => by
      split_ifs with c1 c2; exacts [h a b ⟨r, c1, c2⟩, le_top, zero_le, zero_le]
  rwa [mean_congr p fun a ha => if_pos ha, mean_congr q fun b hb => if_pos hb] at this

section Table
variable {Z V α β : Type} (ν : Z → PMF V)
/-- One read: the noted value, or a fresh one, which is then noted. -/
def read (z : Z) (T : Z → Option V) : PMF (V × (Z → Option V)) :=
  (T z).elim ((ν z).map fun v => (v, update T z (some v))) fun v => PMF.pure (v, T)
/-- A value that no further read changes. -/
def Idle (Φ : (Z → Option V) → ℝ≥0∞) : Prop := ∀ z T, Φ T = mean (read ν z T) fun v => Φ v.2
theorem read_read (z z' : Z) (T) (F : V → (Z → Option V) → ℝ≥0∞) (hF : ∀ v, Idle ν (F v)) :
    mean (read ν z' T) (fun v => F v.1 v.2) = mean (read ν z T) fun u => mean (read ν z' u.2) fun v => F v.1 v.2 := by
  by_cases e : z = z'
  · subst e
    cases c : T z <;> simp [read, c]
  cases c : T z
  swap; · simp [read, c]
  cases c' : T z'
  · have (v : V) : F v (update T z' (some v)) = mean (ν z) fun u => F v (update (update T z (some u)) z' (some v)) := by
      rw [hF v z]; simp [read, update_of_ne e, c, update_comm e]
    simp only [read, c, c', Option.elim_none, mean_map, update_of_ne (Ne.symm e), this]
    exact mean_comm ..
  · simp only [read, c, c', Option.elim_none, Option.elim_some, mean_map, mean_pure, update_of_ne (Ne.symm e)]
    rw [hF _ z]; simp [read, c]
theorem idle_run (q : Prog Z (fun _ => V) α) (F : α → (Z → Option V) → ℝ≥0∞) (hF : ∀ a, Idle ν (F a)) :
    Idle ν fun T => mean (lawWith (read ν) q T) fun r => F r.1 r.2 := by
  induction q with
  | ret a => intro z T; simp only [lawWith, mean_pure]; exact hF a z T
  | draw p k ih => intro z T; simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b z T
  | ask z' k ih => intro z T; simp only [lawWith, mean_bind]; exact read_read ν z z' T _ ih

/-- The program reads only points of `A`, and on a table that holds none of them it has the law `p`. -/
def Once (q : Prog Z (fun _ => V) α) (p : PMF α) (A : Set Z) : Prop := ∀ T : Z → Option V, (∀ z ∈ A, T z = none) →
  Coupled (fun u a => u.1 = a ∧ ∀ z, u.2 z ≠ none → T z ≠ none ∨ z ∈ A) 1 0 (lawWith (read ν) q T) p
variable {ν}
theorem Once.mono {q : Prog Z (fun _ => V) α} {p A B} (h : Once ν q p A) (s : A ⊆ B) : Once ν q p B := fun T hT =>
  (h T fun z hz => hT z (s hz)).mono (fun _ _ r => ⟨r.1, fun z hz => (r.2 z hz).imp_right fun a => s a⟩) le_rfl le_rfl
theorem Once.ret (a : α) : Once ν (pure a) (PMF.pure a) ∅ := fun _ _ => Coupled.pure ⟨rfl, fun _ h => .inl h⟩
theorem Once.draw (p : PMF α) : Once ν (sample p) p ∅ := fun T _ => by
  nth_rewrite 2 [← PMF.map_id p]
  show Coupled _ 1 0 (p.map (·, T)) _
  refine Coupled.map ((Coupled.refl p).mono (fun _ _ e => ?_) le_rfl le_rfl)
  exact ⟨e, fun _ h => .inl h⟩
theorem Once.one (z : Z) (f : V → α) : Once ν (f <$> call (R := fun _ => V) z) ((ν z).map f) {z} := fun T hT => by
  show Coupled _ 1 0 ((read ν z T).bind fun r => PMF.pure (f r.1, r.2)) _
  rw [read, hT z rfl, Option.elim_none, PMF.bind_map]
  refine Coupled.map ((Coupled.refl _).mono (fun _ _ e => ⟨congrArg f e, fun y h => ?_⟩) le_rfl le_rfl)
  by_cases c : y = z
  · exact .inr c
  · exact .inl (by simpa only [update_of_ne c] using h)
theorem Once.bind {q : Prog Z (fun _ => V) α} {p A B} {f : α → Prog Z (fun _ => V) β} {g : α → PMF β} (h : Once ν q p A)
    (hf : ∀ a, Once ν (f a) (g a) B) (d : Disjoint A B) : Once ν (q >>= f) (p.bind g) (A ∪ B) := fun T hT => by
  rw [lawWith_bind]
  have := (h T fun z hz => hT z (.inl hz)).bind (f := fun r => lawWith (read ν) (f r.1) r.2) (f' := g) (k₂ := 1) (ε₂ := 0)
    (Rel₂ := fun u a => u.1 = a ∧ ∀ z, u.2 z ≠ none → T z ≠ none ∨ z ∈ A ∪ B) fun u a r => by
      obtain ⟨rfl, r⟩ := r
      refine (hf u.1 u.2 fun z hz => by_contra fun c => (r z c).elim (· (hT z (.inr hz))) (d.notMem_of_mem_right hz)).mono
        (fun _ _ e => ⟨e.1, fun z hz => ?_⟩) le_rfl le_rfl
      rcases e.2 z hz with c | c
      · exact (r z c).imp_right .inl
      · exact .inr (.inr c)
  rwa [one_mul, add_zero] at this
theorem Once.each : ∀ (n : ℕ) {q : Fin n → Prog Z (fun _ => V) α} {p} (e : ℕ → Z), Injective e →
    (∀ i, Once ν (q i) (p i) {e i.val}) → Once ν (each n q) (each n p) (Set.range e)
  | 0, _, _, _, _, _ => (Once.ret _).mono (Set.empty_subset _)
  | n + 1, _, _, e, he, h => ((h 0).bind (fun a => ((Once.each n (fun i => e (i + 1)) (fun _ _ c => by have := he c; omega)
      fun i => h i.succ).bind (fun _ => Once.ret _) (Set.disjoint_empty _))) (by
        rw [Set.union_empty, Set.disjoint_singleton_left]; rintro ⟨i, c⟩; have := he c; simp at this)).mono (by
          rw [Set.union_empty]; rintro _ (rfl | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩)
theorem Once.mapM {γ : Type} {q : γ → Prog Z (fun _ => V) α} {p : γ → PMF α} {A : γ → Set Z} (h : ∀ x, Once ν (q x) (p x) (A x)) :
    ∀ l : List γ, l.Pairwise (fun x y => Disjoint (A x) (A y)) → Once ν (l.mapM q) (l.mapM p) {z | ∃ x ∈ l, z ∈ A x}
  | [], _ => (Once.ret _).mono (Set.empty_subset _)
  | x :: l, d => by
    rw [List.mapM_cons, List.mapM_cons]
    refine ((h x).bind (fun a => (Once.mapM h l d.of_cons).bind (fun _ => Once.ret _) (Set.disjoint_empty _)) ?_).mono ?_
    · rw [Set.union_empty, Set.disjoint_left]
      rintro z hz ⟨y, hy, c⟩
      exact (List.rel_of_pairwise_cons d hy).notMem_of_mem_left hz c
    · rw [Set.union_empty]; rintro z (c | ⟨y, hy, c⟩)
      exacts [⟨x, List.mem_cons_self, c⟩, ⟨y, List.mem_cons_of_mem _ hy, c⟩]
end Table
theorem mapM_length {γ α : Type} (p : γ → PMF α) : ∀ (l : List γ), ∀ r ∈ (l.mapM p).support, r.length = l.length
  | [], r, hr => by rw [List.mapM_nil] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | x :: l, r, hr => by
    rw [List.mapM_cons] at hr
    obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact congrArg (· + 1) (mapM_length p l b hb)

/-- **Early reads, late draws.** The host `k₂` is `k₁` with idle reads, and `k₁` follows `l` on tables that `J` admits. -/
theorem defer {M N Z V σ α : Type} {R : M → Type} (ν : Z → PMF V)
    (k₂ k₁ : (x : M) → N × (Z → Option V) × σ → PMF (R x × N × (Z → Option V) × σ)) (l : (x : M) → N × σ → PMF (R x × N × σ))
    (J : N → (Z → Option V) → Prop)
    (h₀ : ∀ x t s (Φ : R x × N × (Z → Option V) × σ → ℝ≥0∞), (∀ r t s, Idle ν fun T => Φ (r, t, T, s)) →
      (Idle ν fun T => mean (k₁ x (t, T, s)) Φ) ∧ ∀ T, mean (k₂ x (t, T, s)) Φ = mean (k₁ x (t, T, s)) Φ)
    (h₁ : ∀ x t T s, J t T → Coupled (fun u v => u.1 = v.1 ∧ (u.2.1, u.2.2.2) = v.2 ∧ J u.2.1 u.2.2.1) 1 0 (k₁ x (t, T, s)) (l x (t, s)))
    (φ : α → σ → ℝ≥0∞) (hφ : ∀ a s, φ a s ≤ 1) (p : Prog M R α) (t T s) (j : J t T) :
    mean (lawWith k₂ p (t, T, s)) (fun r => φ r.1 r.2.2.2) ≤ mean (lawWith l p (t, s)) fun r => φ r.1 r.2.2 := by
  have a : (∀ t s, Idle ν fun T => mean (lawWith k₁ p (t, T, s)) fun r => φ r.1 r.2.2.2) ∧ ∀ t T s,
      mean (lawWith k₂ p (t, T, s)) (fun r => φ r.1 r.2.2.2) = mean (lawWith k₁ p (t, T, s)) fun r => φ r.1 r.2.2.2 := by
    clear j t T s
    induction p with
    | ret a => exact ⟨fun t s z T => by simp only [lawWith, mean_pure, mean_const], fun _ _ _ => rfl⟩
    | draw d k ih =>
      simp only [lawWith, mean_bind]
      exact ⟨fun t s z T => by rw [mean_comm]; exact mean_congr _ fun b _ => (ih b).1 t s z T,
        fun t T s => mean_congr _ fun b _ => (ih b).2 t T s⟩
    | ask x k ih =>
      simp only [lawWith, mean_bind]
      have := fun t s => h₀ x t s (fun w => mean (lawWith k₁ (k w.1) w.2) fun r => φ r.1 r.2.2.2) fun r t s => (ih r).1 t s
      exact ⟨fun t s => (this t s).1, fun t T s => (mean_congr _ fun w _ => (ih w.1).2 w.2.1 w.2.2.1 w.2.2.2).trans ((this t s).2 T)⟩
  rw [a.2]
  clear a
  induction p generalizing t T s with
  | ret a => simp only [lawWith, mean_pure, le_refl]
  | draw d k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b t T s j
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (h₁ x t T s j _ _ (fun _ => mean_le_one _ fun _ => hφ _ _) fun u v e => ?_).trans_eq (by rw [one_mul, add_zero])
    obtain ⟨e1, e2, e3⟩ := e
    rw [← e1, ← e2]
    exact ih u.1 u.2.1 u.2.2.1 u.2.2.2 e3
end Refine.Nilas.Code
