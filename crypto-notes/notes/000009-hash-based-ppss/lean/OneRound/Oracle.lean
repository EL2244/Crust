import OneRound.Prob

/-! Oracle algorithms: queried points, composition, partial oracles, and redrawing the unread part of an oracle. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} {α β : Type}

abbrev Oracle (Y : X → Type) := ∀ x, Y x

def Alg.bind : Alg Y α → (α → Alg Y β) → Alg Y β
  | .ret a, f => f a
  | .ask x next, f => .ask x fun y => (next y).bind f

/-- The points that a run queries. -/
noncomputable def Alg.queried (O : Oracle Y) : Alg Y α → Finset X
  | .ret _ => ∅
  | .ask x next => insert x ((next (O x)).queried O)

@[simp] theorem Alg.run_bind (O : Oracle Y) (A : Alg Y α) (f : α → Alg Y β) :
    (A.bind f).run O = (f (A.run O)).run O := by
  induction A with
  | ret a => rfl
  | ask x next ih => exact ih _

theorem Alg.Queries.mono {A : Alg Y α} {m n : ℕ} (h : A.Queries m) (hmn : m ≤ n) : A.Queries n := by
  induction A generalizing m n with
  | ret a => trivial
  | ask x next ih =>
    match m, n, h, hmn with
    | m + 1, n + 1, h, hmn => exact fun y => ih y (h y) (by omega)

theorem Alg.Queries.bind {A : Alg Y α} {f : α → Alg Y β} {m n : ℕ} (h : A.Queries m) (hf : ∀ a, (f a).Queries n) :
    (A.bind f).Queries (m + n) := by
  induction A generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_left n m)
  | ask x next ih =>
    match m, h with
    | m + 1, h => rw [Nat.add_right_comm]; exact fun y => ih y (h y)

theorem Alg.Queries.map {A : Alg Y α} {n : ℕ} (h : A.Queries n) (f : α → β) :
    (A.bind fun a => .ret (f a)).Queries n := h.bind (n := 0) fun _ => trivial

theorem Alg.Queries.card_queried {A : Alg Y α} {n : ℕ} (h : A.Queries n) (O : Oracle Y) : (A.queried O).card ≤ n := by
  induction A generalizing n with
  | ret a => simp [Alg.queried]
  | ask x next ih =>
    match n, h with
    | n + 1, h => exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih _ (h _)))

theorem Alg.run_congr (A : Alg Y α) {O O' : Oracle Y} (h : ∀ x ∈ A.queried O, O' x = O x) : A.run O' = A.run O := by
  induction A with
  | ret a => rfl
  | ask x next ih =>
    rw [run, h x (mem_insert_self _ _)]
    exact ih _ fun z hz => h z (mem_insert_of_mem hz)

theorem Alg.queried_congr (A : Alg Y α) {O O' : Oracle Y} (h : ∀ x ∈ A.queried O, O' x = O x) :
    A.queried O' = A.queried O := by
  induction A with
  | ret a => rfl
  | ask x next ih =>
    rw [queried, h x (mem_insert_self _ _), ih _ fun z hz => h z (mem_insert_of_mem hz), queried]

/-- The same algorithm, which also returns the points that it queried. -/
noncomputable def Alg.trace : Alg Y α → Alg Y (α × Finset X)
  | .ret a => .ret (a, ∅)
  | .ask x next => .ask x fun y => (next y).trace.bind fun r => .ret (r.1, insert x r.2)

theorem Alg.run_trace (O : Oracle Y) (A : Alg Y α) : A.trace.run O = (A.run O, A.queried O) := by
  induction A with
  | ret a => rfl
  | ask x next ih => simp [trace, run, queried, ih]

theorem Alg.Queries.trace {A : Alg Y α} {n : ℕ} (h : A.Queries n) : A.trace.Queries n := by
  induction A generalizing n with
  | ret a => trivial
  | ask x next ih =>
    match n, h with
    | n + 1, h => exact fun y => (ih y (h y)).map _

/-- Runs one algorithm for each index in `s`. -/
theorem Alg.exists_pi_finset {ι : Type} {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) (s : Finset ι) :
    ∃ A : Alg Y (∀ i ∈ s, γ i), (∀ O, A.run O = fun i _ => (f i).run O) ∧
      ∀ n : ι → ℕ, (∀ i, (f i).Queries (n i)) → A.Queries (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.ret (Pi.empty γ), fun O => by funext i hi; simp at hi, fun _ _ => trivial⟩
  | insert a s ha ih =>
    obtain ⟨A, hrun, hq⟩ := ih
    refine ⟨(f a).bind fun y => A.bind fun g => .ret (Pi.cons s a y g), fun O => ?_, fun n hn => ?_⟩
    · funext i hi
      rcases eq_or_ne a i with rfl | hne
      · simp [run, Pi.cons_same]
      · simp [run, Pi.cons_ne hne, hrun]
    · rw [sum_insert ha]
      exact (hn a).bind fun y => (hq n hn).map _

theorem Alg.exists_pi {ι : Type} [Fintype ι] {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) :
    ∃ A : Alg Y (∀ i, γ i), (∀ O, A.run O = fun i => (f i).run O) ∧
      ∀ n : ι → ℕ, (∀ i, (f i).Queries (n i)) → A.Queries (∑ i, n i) := by
  obtain ⟨A, hrun, hq⟩ := exists_pi_finset f univ
  exact ⟨A.bind fun g => .ret fun i => g i (mem_univ i), fun O => by simp [run, hrun],
    fun n hn => (hq n hn).map _⟩

/-- Runs one algorithm for each index. -/
noncomputable def Alg.pi {ι : Type} [Fintype ι] {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) : Alg Y (∀ i, γ i) :=
  (Alg.exists_pi f).choose

@[simp] theorem Alg.run_pi {ι : Type} [Fintype ι] {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) (O : Oracle Y) :
    (Alg.pi f).run O = fun i => (f i).run O := (Alg.exists_pi f).choose_spec.1 O

theorem Alg.Queries.pi {ι : Type} [Fintype ι] {γ : ι → Type} {f : ∀ i, Alg Y (γ i)} {n : ι → ℕ}
    (h : ∀ i, (f i).Queries (n i)) : (Alg.pi f).Queries (∑ i, n i) := (Alg.exists_pi f).choose_spec.2 n h

/-- A set of query-answer pairs. -/
abbrev Part (Y : X → Type) := ∀ x, Option (Y x)

/-- The oracle that answers by `E` where `E` has a pair, and by `R` elsewhere. -/
def Part.fill (E : Part Y) (R : Oracle Y) : Oracle Y := fun x => (E x).getD (R x)

def Part.Agrees (E : Part Y) (O : Oracle Y) : Prop := ∀ x y, E x = some y → O x = y

noncomputable def Part.dom [Fintype X] (E : Part Y) : Finset X := univ.filter fun x => E x ≠ none

theorem Part.agrees_fill (E : Part Y) (R : Oracle Y) : E.Agrees (E.fill R) :=
  fun x y h => by simp [fill, h]

theorem Part.Agrees.update {E : Part Y} {O : Oracle Y} (h : E.Agrees O) (x : X) :
    Part.Agrees (Function.update E x (some (O x))) O := by
  intro x' y hy
  by_cases hx : x' = x
  · subst hx; simpa using hy
  · exact h x' y (by rwa [Function.update_of_ne hx] at hy)

theorem Part.dom_update [Fintype X] (E : Part Y) (x : X) (y : Y x) :
    Part.dom (Function.update E x (some y)) = insert x E.dom := by
  ext x'
  by_cases hx : x' = x
  · subst hx; simp [Part.dom]
  · simp [Part.dom, hx]

theorem Part.Agrees.congr [Fintype X] {E : Part Y} {O O' : Oracle Y} (hE : E.Agrees O) (h : ∀ x ∈ E.dom, O' x = O x) :
    E.Agrees O' := fun x y hx => (h x (by simp [Part.dom, hx])).trans (hE x y hx)

/-- Two oracles that agree with `E` are equal on its domain. -/
theorem Part.Agrees.eq_on [Fintype X] {E : Part Y} {O O' : Oracle Y} (h : E.Agrees O) (h' : E.Agrees O') {x : X} (hx : x ∈ E.dom) :
    O x = O' x := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hx).2
  rw [h x y hy, h' x y hy]

theorem Part.fill_of_notMem [Fintype X] {E : Part Y} {x : X} (hx : x ∉ E.dom) (R : Oracle Y) : E.fill R x = R x := by
  simp_all [Part.fill, Part.dom]

/-- The algorithm that takes the answers of `E` in place of those of the oracle. -/
def Alg.over (E : Part Y) : Alg Y α → Alg Y α
  | .ret a => .ret a
  | .ask x next => match E x with
    | some y => (next y).over E
    | none => .ask x fun y => (next y).over E

theorem Alg.run_over (E : Part Y) (O : Oracle Y) (A : Alg Y α) : (A.over E).run O = A.run (E.fill O) := by
  induction A with
  | ret a => rfl
  | ask x next ih => cases hx : E x <;> simp [Alg.over, run, Part.fill, hx, ih]

theorem Alg.Queries.over {A : Alg Y α} {n : ℕ} (h : A.Queries n) (E : Part Y) : (A.over E).Queries n := by
  induction A generalizing n with
  | ret a => trivial
  | ask x next ih =>
    match n, h with
    | n + 1, h =>
      rw [Alg.over]
      cases E x with
      | none => exact fun y => ih y (h y)
      | some y => exact (ih y (h y)).mono (Nat.le_succ n)

/-- A set of points that is determined by the values of the oracle on it. -/
def Stopping (S : Oracle Y → Finset X) : Prop := ∀ O O', (∀ x ∈ S O, O' x = O x) → S O' = S O

theorem Stopping.piecewise {S : Oracle Y → Finset X} (h : Stopping S) (O R : Oracle Y) :
    S ((S O).piecewise O R) = S O :=
  h _ _ fun _ hx => piecewise_eq_of_mem _ _ _ hx

theorem Stopping.involutive_swap {S : Oracle Y → Finset X} (h : Stopping S) :
    Function.Involutive fun p : Oracle Y × Oracle Y => ((S p.1).piecewise p.1 p.2, (S p.1).piecewise p.2 p.1) := by
  intro p
  ext x <;> by_cases hx : x ∈ S p.1 <;> simp [h.piecewise p.1 p.2, hx]

variable [Fintype X] [∀ x, Fintype (Y x)]

/-- Exchanging two independent oracles outside such a set keeps their joint law. -/
theorem expect_swap {S : Oracle Y → Finset X} (h : Stopping S) (f : Oracle Y → Oracle Y → ℝ) :
    𝔼 R, 𝔼 R', f R R' = 𝔼 R, 𝔼 R', f ((S R).piecewise R R') ((S R).piecewise R' R) := by
  have := Fintype.expect_bijective _ h.involutive_swap.bijective _ (Function.uncurry f) fun _ => rfl
  simpa [expect_prod] using this.symm

theorem expect_redraw [∀ x, Nonempty (Y x)] {S : Oracle Y → Finset X} (h : Stopping S) (f : Oracle Y → ℝ) :
    𝔼 O, f O = 𝔼 O, 𝔼 R, f ((S O).piecewise O R) := by
  simpa using expect_swap h fun O _ => f O

end OneRound
