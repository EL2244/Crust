import OneRound.Play

/-! General lemmas on runs of the full game, and the chance of a second point with the check value. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α β σ : Type}

theorem Alg.mem_queried_ask {O : Oracle Y} {x z : X} {next : Y x → Alg Y α} :
    z ∈ (Alg.ask x next).queried O ↔ z = x ∨ z ∈ (next (O x)).queried O := mem_insert

theorem Alg.mem_queried_sub (O : Oracle Y') (f : ∀ x, Alg Y' (Y x)) (A : Alg Y α) {x'} (h : x' ∈ (A.sub f).queried O) :
    ∃ x, x' ∈ (f x).queried O := by
  induction A with
  | ret a => simp [sub, queried] at h
  | ask x next ih =>
    rw [sub, queried_bind, mem_union] at h
    exact h.elim (fun h => ⟨x, h⟩) (ih _)

theorem Alg.inr_notMem_left {Z : X' → Type} (O : Oracle (Both Y Z)) (A : Alg Y α) (p : X') :
    Sum.inr p ∉ (A.left (Z := Z)).queried O := fun h => by
  obtain ⟨x, hx⟩ := mem_queried_sub O _ A h
  simp [inl, queried] at hx

theorem Alg.run_once {Γ : Type} (O : Oracle Y) (Z : X' → Γ) (A : Alg (Both Y fun _ : X' => Γ) α)
    (h : ∀ p p', Sum.inr p ∈ A.queried (O.both Z) → Sum.inr p' ∈ A.queried (O.both Z) → p = p') :
    A.once.run (O.both Z) = A.run (O.both Z) := by
  induction A with
  | ret a => rfl
  | ask x next ih =>
    cases x with
    | inl x => exact ih _ fun p p' hp hp' => h p p' (mem_queried_ask.2 (.inr hp)) (mem_queried_ask.2 (.inr hp'))
    | inr x =>
      simp only [once, run, run_sub]
      refine run_congr _ fun z hz => ?_
      cases z with
      | inl z => rfl
      | inr z => exact congrArg Z (h x z (mem_queried_ask.2 (.inl rfl)) (mem_queried_ask.2 (.inr hz)))

/-- The run comes to a state and a query with `p`. -/
def Alg.Reach (step : σ → ∀ x, Y x × σ) (ok : σ → Prop) (p : σ → X → Prop) : Alg Y Bool → σ → Prop
  | .ret _, _ => False
  | .ask x next, s => p s x ∨ (ok (step s x).2 ∧ (next (step s x).1).Reach step ok p (step s x).2)

theorem Alg.reach_of_queried (O : Oracle Y') (step : σ → ∀ x, Alg Y' (Y x × σ)) (ok : σ → Prop) (A : Alg Y Bool) (s : σ)
    {x'} (h : x' ∈ (A.play step ok s).queried O) :
    A.Reach (fun s x => (step s x).run O) ok (fun s x => x' ∈ (step s x).queried O) s := by
  induction A generalizing s with
  | ret a => simp [play, queried] at h
  | ask x next ih =>
    rw [play, queried_bind, mem_union] at h
    refine h.imp_right fun h => ?_
    split_ifs at h with hok
    · exact ⟨hok, ih _ _ h⟩
    · simp [queried] at h

section
variable {step step' : σ → ∀ x, Y x × σ} {ok : σ → Prop} {p q : σ → X → Prop}

theorem Alg.Reach.mono {A : Alg Y Bool} {s : σ} (h : A.Reach step ok p s) (hp : ∀ s x, p s x → q s x) :
    A.Reach step ok q s := by
  induction A generalizing s with
  | ret a => exact h
  | ask x next ih => exact h.imp (hp _ _) (And.imp_right (ih _))

theorem Alg.Reach.exists {A : Alg Y Bool} {s : σ} {r : β → σ → X → Prop} (h : A.Reach step ok (fun s x => ∃ a, r a s x) s) :
    ∃ a, A.Reach step ok (r a) s := by
  induction A generalizing s with
  | ret a => exact h.elim
  | ask x next ih => exact h.elim (fun ⟨a, h⟩ => ⟨a, .inl h⟩) fun h => (ih _ h.2).imp fun _ h' => .inr ⟨h.1, h'⟩

theorem Alg.not_reach {Done : σ → Prop} (keep : ∀ s x, Done s → Done (step s x).2) (no : ∀ s x, Done s → ¬ p s x)
    (A : Alg Y Bool) (s : σ) (h : Done s) : ¬ A.Reach step ok p s := by
  induction A generalizing s with
  | ret a => exact id
  | ask x next ih => exact fun r => r.elim (no s x h) fun r => ih _ _ (keep s x h) r.2

/-- A kind of step that closes the way to itself is taken once. -/
theorem Alg.reach_unique {Done : σ → Prop} (keep : ∀ s x, Done s → Done (step s x).2) (no : ∀ s x, Done s → ¬ p s x)
    (close : ∀ s x, p s x → Done (step s x).2) (f : σ → X → β → Prop) (one : ∀ s x a b, f s x a → f s x b → a = b)
    (A : Alg Y Bool) (s : σ) {a b : β} (ha : A.Reach step ok (fun s x => p s x ∧ f s x a) s)
    (hb : A.Reach step ok (fun s x => p s x ∧ f s x b) s) : a = b := by
  induction A generalizing s with
  | ret _ => exact ha.elim
  | ask x next ih =>
    have later {c} (h : p s x) : ¬ (next (step s x).1).Reach step ok (fun s x => p s x ∧ f s x c) (step s x).2 :=
      not_reach keep (fun s x d h => no s x d h.1) _ _ (close s x h)
    obtain ha | ha := ha <;> obtain hb | hb := hb
    exacts [one _ _ _ _ ha.2 hb.2, (later ha.1 hb.2).elim, (later hb.1 ha.2).elim, ih _ _ ha.2 hb.2]

theorem Alg.drive_congr (same : ∀ s x, ¬ p s x → step' s x = step s x) (A : Alg Y Bool) (s : σ)
    (h : ¬ A.Reach step ok p s) :
    A.drive step' ok s = A.drive step ok s ∧ ∀ q, A.Reach step' ok q s ↔ A.Reach step ok q s := by
  induction A generalizing s with
  | ret a => exact ⟨rfl, fun _ => Iff.rfl⟩
  | ask x next ih =>
    simp only [Reach, not_or, not_and] at h
    simp only [drive, Reach, same s x h.1]
    by_cases hok : ok (step s x).2
    · simp [hok, ih _ _ (h.2 hok)]
    · simp [hok]

theorem Alg.Ever.or {A : Alg Y Bool} {s : σ} (h : A.Ever step ok (fun s x => p s x ∨ q s x) s) :
    A.Ever step ok p s ∨ A.Ever step ok q s := by
  induction A generalizing s with
  | ret a => exact h.elim
  | ask x next ih =>
    obtain ⟨hok, (h | h) | h⟩ := h
    exacts [.inl ⟨hok, .inl h⟩, .inr ⟨hok, .inl h⟩, (ih _ h).imp (⟨hok, .inr ·⟩) (⟨hok, .inr ·⟩)]

/-- What a step within the bounds leaves in the state, and later steps keep, is in the last state. -/
theorem Alg.Ever.drive {Q : σ → Prop} (keep : ∀ s x, Q s → Q (step s x).2) (make : ∀ s x, p s x → Q (step s x).2)
    {A : Alg Y Bool} {s : σ} (h : A.Ever step ok p s) : Q (A.drive step ok s).2 := by
  induction A generalizing s with
  | ret a => exact h.elim
  | ask x next ih =>
    rw [Alg.drive, ite_eq_left h.1]
    refine h.2.elim (fun hp => ?_) (ih _)
    refine Alg.drive_inv (bad := fun _ _ => False) (fun s x hs _ _ => keep s x hs) _ _ (make s x hp) ?_
    generalize next _ = B
    generalize (step s x).2 = t
    induction B generalizing t with
    | ret => exact id
    | ask _ _ ih => exact fun h => h.2.elim id (ih _ _)

end

/-- A run reads a uniform function `H` at `y₀` and at the points `pt s x` of at most `n` steps. It rarely meets a point
whose value has the first block of `H y₀`. -/
theorem Pr_collision {P V : Type} [Fintype (P → V × V)] [Fintype V] [Nonempty V] (y₀ : P) (A : V × V → Alg Y Bool)
    (step : (P → V × V) → σ → ∀ x, Y x × σ) (ok : σ → Prop) (pt : σ → X → Option P) (Inv : (P → V × V) → σ → Prop)
    (cnt : σ → ℕ) (n : ℕ) (s₀ : σ) (start : ∀ H, Inv H s₀) (zero : cnt s₀ = 0)
    (keep : ∀ H s x, Inv H s → Inv H (step H s x).2)
    (read : ∀ H H' s x, H' y₀ = H y₀ → (∀ y, pt s x = some y → H' y = H y) → step H' s x = step H s x)
    (pay : ∀ H s x, Inv H s → cnt s + (if pt s x = none then 0 else 1) ≤ cnt (step H s x).2)
    (bound : ∀ s, ok s → cnt s ≤ n) :
    Pr (fun H : P → V × V => (A (H y₀)).Ever (step H) ok (fun s x => ∃ y, pt s x = some y ∧ y ≠ y₀ ∧ (H y).1 = (H y₀).1) s₀) ≤
      n / Fintype.card V := by
  let step' (H : P → V × V) (s : σ × Finset P) (x : X) : Y x × σ × Finset P :=
    ((step H s.1 x).1, (step H s.1 x).2, s.2 ∪ (pt s.1 x).toFinset)
  let bad (H : P → V × V) (s : σ × Finset P) (x : X) := ∃ y, pt s.1 x = some y ∧ y ∉ s.2 ∧ y ≠ y₀ ∧ (H y).1 = (H y₀).1
  have first (H) (B : Alg Y Bool) (s seen) (hs : ∀ y ∈ seen, y ≠ y₀ → (H y).1 ≠ (H y₀).1)
      (h : B.Ever (step H) ok (fun s x => ∃ y, pt s x = some y ∧ y ≠ y₀ ∧ (H y).1 = (H y₀).1) s) :
      B.Ever (step' H) (ok ·.1) (bad H) (s, seen) := by
    induction B generalizing s seen with
    | ret => exact h
    | ask x next ih =>
      refine ⟨h.1, ?_⟩
      by_cases now : ∃ y, pt s x = some y ∧ y ≠ y₀ ∧ (H y).1 = (H y₀).1
      · obtain ⟨y, hy, ne, e⟩ := now
        exact .inl ⟨y, hy, fun m => hs y m ne e, ne, e⟩
      · refine .inr (ih _ _ _ (fun y hy ne e => ?_) (h.2.resolve_left now))
        obtain hy | hy := mem_union.1 hy
        exacts [hs y hy ne e, now ⟨y, by simpa using hy, ne, e⟩]
  have pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine (Pr_mono fun H => first H _ s₀ ∅ (by simp)).trans ?_
  refine (Pr_ever (fun H : P → V × V => A (H y₀)) step' (ok ·.1) bad (fun H s => Inv H s.1)
    (fun s H H' => H' y₀ = H y₀ ∧ ∀ y ∈ s.2, H' y = H y) (fun s x => (if pt s.1 x = none then 0 else 1 : ℕ) / Fintype.card V)
    (fun s => cnt s.1 / Fintype.card V) (n / Fintype.card V) (s₀, ∅) start (fun H H' h => by rw [h.1])
    (by simp only [zero]; gcongr; omega) (fun H s x h _ => keep H _ x h) ?_ ?_ ?_ ?_).trans_eq
    (by simp [zero])
  · intro H H' s x _ _ h
    refine ⟨⟨h.1, fun y hy => h.2 y (mem_union_left _ hy)⟩, ?_⟩
    simp only [step', read H H' s.1 x h.1 fun y hy => h.2 y (mem_union_right _ (by simpa using hy))]
  · intro s x U _ closed
    by_cases fresh : ∃ y, pt s.1 x = some y ∧ y ∉ s.2 ∧ y ≠ y₀
    · obtain ⟨y, hy, new, ne⟩ := fresh
      refine (card_bad_le (· y) (fun H v => Function.update H y v) U (bad · s x) (Fintype.card V)
        (fun H hH v => closed H hH _ ⟨by simp [ne.symm], fun z hz => ?_⟩) (by simp) (by simp) fun H _ => ?_).trans_eq ?_
      · exact Function.update_of_ne (fun e : z = y => new (e ▸ hz)) _ _
      · refine (card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) fun a ha b hb e => ?_).trans_eq card_univ
        simp only [bad, hy, coe_filter, mem_univ, true_and, Option.some.injEq, exists_eq_left', Function.update_self,
          Function.update_of_ne ne.symm, Set.mem_ofPred_eq] at ha hb
        exact Prod.ext (ha.2.2.trans hb.2.2.symm) e
      · simp only [hy, Fintype.card_prod]
        push_cast
        field_simp
    · have (H : P → V × V) : ¬ bad H s x := fun ⟨y, a, b, c, _⟩ => fresh ⟨y, a, b, c⟩
      simp only [this, filter_false, card_empty, Nat.cast_zero]
      positivity
  · intro H s x h _
    rw [← add_div]
    gcongr
    exact_mod_cast pay H s.1 x h
  · intro H s _ h
    gcongr
    exact bound _ h

end OneRound
