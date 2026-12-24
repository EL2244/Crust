import OneRound.Oracle

/-! The learner of heavy queries, after Barak and Mahmoody. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} [Fintype X]

/-- An experiment: each outcome has an oracle, an observed value and a set of queried points. -/
structure Scene (Y : X → Type) (Ω M : Type) where
  oracle : Ω → Oracle Y
  seen : Ω → M
  asked : Ω → Finset X

variable {Ω M : Type} [Fintype Ω] (s : Scene Y Ω M) (θ : ℝ)

/-- The outcomes that fit the observed value and the pairs learned. -/
noncomputable def Scene.fits (m : M) (E : Part Y) : Finset Ω :=
  univ.filter fun ω => s.seen ω = m ∧ E.Agrees (s.oracle ω)

def Scene.Heavy (m : M) (E : Part Y) (x : X) : Prop :=
  E x = none ∧ θ ≤ 𝔼 ω ∈ s.fits m E, if x ∈ s.asked ω then (1 : ℝ) else 0

/-- Queries a heavy point as long as there is one, at most `n` times. -/
noncomputable def Scene.learn (m : M) : ℕ → Part Y → Alg Y (Part Y)
  | 0, E => .ret E
  | n + 1, E =>
    if h : ∃ x, s.Heavy θ m E x then .ask h.choose fun y => learn m n (Function.update E h.choose (some y)) else .ret E

def Scene.Done (m : M) (E : Part Y) : Prop := ∀ x, ¬ s.Heavy θ m E x

theorem Scene.learn_of_done {m : M} {E : Part Y} (h : s.Done θ m E) (n : ℕ) : s.learn θ m n E = .ret E := by
  cases n with
  | zero => rfl
  | succ n => exact dite_eq_right (not_exists.2 h)

/-- Unless it is done, the learner queries a heavy point that depends only on `m` and `E`. -/
theorem Scene.done_or_asks (m : M) (E : Part Y) : s.Done θ m E ∨ ∃ x, s.Heavy θ m E x ∧
    ∀ n, s.learn θ m (n + 1) E = .ask x fun y => s.learn θ m n (Function.update E x (some y)) := by
  by_cases h : ∃ x, s.Heavy θ m E x
  · exact .inr ⟨h.choose, h.choose_spec, fun n => dite_eq_left h⟩
  · exact .inl (not_exists.1 h)

theorem Scene.learn_queries (m : M) (n : ℕ) (E : Part Y) : (s.learn θ m n E).Queries n := by
  induction n generalizing E with
  | zero => trivial
  | succ n ih =>
    obtain h | ⟨x, -, h⟩ := s.done_or_asks θ m E
    · rw [s.learn_of_done θ h]; trivial
    · rw [h]; exact fun y => ih _

theorem Scene.learn_extends (m : M) (n : ℕ) (E : Part Y) (O : Oracle Y) {x : X} {y : Y x} (h : E x = some y) :
    (s.learn θ m n E).run O x = some y := by
  induction n generalizing E with
  | zero => exact h
  | succ n ih =>
    obtain hd | ⟨x', hx', ha⟩ := s.done_or_asks θ m E
    · rw [s.learn_of_done θ hd]; exact h
    · have : x ≠ x' := by rintro rfl; simp [hx'.1] at h
      rw [ha]; exact ih _ (by rwa [Function.update_of_ne this])

theorem Scene.learn_agrees (m : M) (n : ℕ) {E : Part Y} {O : Oracle Y} (h : E.Agrees O) :
    ((s.learn θ m n E).run O).Agrees O := by
  induction n generalizing E with
  | zero => exact h
  | succ n ih =>
    obtain hd | ⟨x, -, ha⟩ := s.done_or_asks θ m E
    · rw [s.learn_of_done θ hd]; exact h
    · rw [ha]; exact ih (h.update x)

theorem Scene.dom_learn (m : M) (n : ℕ) (E : Part Y) (O : Oracle Y) :
    ((s.learn θ m n E).run O).dom = E.dom ∪ (s.learn θ m n E).queried O := by
  induction n generalizing E with
  | zero => simp [Scene.learn, Alg.run, Alg.queried]
  | succ n ih =>
    obtain hd | ⟨x, -, ha⟩ := s.done_or_asks θ m E
    · simp [s.learn_of_done θ hd, Alg.run, Alg.queried]
    · simp [ha, Alg.run, Alg.queried, ih, Part.dom_update]

/-- The learner keeps the answer to each of its queries. -/
theorem Scene.learn_of_queried (m : M) (n : ℕ) (E : Part Y) (O : Oracle Y) {x : X}
    (h : x ∈ (s.learn θ m n E).queried O) : (s.learn θ m n E).run O x = some (O x) := by
  induction n generalizing E with
  | zero => simp [Scene.learn, Alg.queried] at h
  | succ n ih =>
    obtain hd | ⟨x', -, ha⟩ := s.done_or_asks θ m E
    · simp [s.learn_of_done θ hd, Alg.queried] at h
    · rw [ha] at h ⊢
      obtain rfl | h := mem_insert.1 h
      · exact s.learn_extends θ m n _ O (Function.update_self ..)
      · exact ih _ h

/-- The pairs learned determine the run of the learner. -/
theorem Scene.learn_of_agrees (m : M) (n : ℕ) (E : Part Y) {O O' : Oracle Y}
    (h : ((s.learn θ m n E).run O).Agrees O') : (s.learn θ m n E).run O' = (s.learn θ m n E).run O :=
  Alg.run_congr _ fun x hx => h x _ (s.learn_of_queried θ m n E O hx)

theorem Scene.run_learn_succ (m : M) (n : ℕ) (E : Part Y) (O : Oracle Y) :
    (s.learn θ m (n + 1) E).run O = (s.learn θ m 1 ((s.learn θ m n E).run O)).run O := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih =>
    obtain hd | ⟨x, -, ha⟩ := s.done_or_asks θ m E
    · simp [s.learn_of_done θ hd, Alg.run]
    · rw [ha, ha]; exact ih _

/-- What the learner holds at the end, in the outcome `ω`. -/
noncomputable def Scene.history (n : ℕ) (E : Part Y) (ω : Ω) : M × Part Y :=
  (s.seen ω, (s.learn θ (s.seen ω) n E).run (s.oracle ω))

theorem Scene.fibre_history (n : ℕ) {E : Part Y} (hE : ∀ ω, E.Agrees (s.oracle ω)) (ω : Ω) :
    fibre (s.history θ n E) (s.history θ n E ω) = s.fits (s.history θ n E ω).1 (s.history θ n E ω).2 := by
  ext ω'
  simp only [fibre, Scene.fits, mem_filter, mem_univ, true_and]
  simp only [Scene.history, Prod.mk.injEq, and_congr_right_iff]
  intro hm
  rw [hm]
  exact ⟨fun h => h ▸ s.learn_agrees θ _ n (hE ω'), s.learn_of_agrees θ _ n E⟩

/-- The number of points of `E` that are queried in the outcome `ω`. -/
noncomputable def Scene.found (E : Part Y) (ω : Ω) : ℝ := (s.asked ω ∩ E.dom).card

/-- One more query of a learner that is not done finds a queried point with probability `θ`. -/
theorem Scene.le_found_step (m : M) (E : Part Y) {_ : Decidable ¬ s.Done θ m E} :
    θ * (if ¬ s.Done θ m E then 1 else 0) ≤
      𝔼 ω ∈ s.fits m E, (s.found ((s.learn θ m 1 E).run (s.oracle ω)) ω - s.found E ω) := by
  obtain hd | ⟨x, hx, ha⟩ := s.done_or_asks θ m E
  · simp [hd, s.learn_of_done θ hd, Alg.run]
  · rw [ite_eq_left fun hd => hd x hx, mul_one]
    refine hx.2.trans_eq (expect_congr rfl fun ω _ => ?_)
    have : x ∉ E.dom := by simp [Part.dom, hx.1]
    rw [ha 0]
    by_cases h : x ∈ s.asked ω <;> simp [Scene.learn, Alg.run, Scene.found, Part.dom_update, h, this]

theorem Scene.expect_found_succ (n : ℕ) {E : Part Y} (hE : ∀ ω, E.Agrees (s.oracle ω)) :
    θ * Pr (fun ω => ¬ s.Done θ (s.history θ n E ω).1 (s.history θ n E ω).2) ≤
      (𝔼 ω, s.found (s.history θ (n + 1) E ω).2 ω) - 𝔼 ω, s.found (s.history θ n E ω).2 ω := by
  have := expect_resample (s.history θ n E) fun ω t =>
    s.found ((s.learn θ t.1 1 t.2).run (s.oracle ω)) ω - s.found t.2 ω
  simp only [s.fibre_history θ n hE] at this
  rw [← expect_sub_distrib, Pr, mul_expect]
  refine (expect_le_expect fun ω _ => s.le_found_step θ _ _).trans_eq (this.symm.trans ?_)
  simp only [Scene.history, s.run_learn_succ θ _ n]

theorem Scene.done_succ {n : ℕ} {E : Part Y} {ω : Ω} (h : s.Done θ (s.history θ n E ω).1 (s.history θ n E ω).2) :
    s.history θ (n + 1) E ω = s.history θ n E ω :=
  Prod.ext rfl <| (s.run_learn_succ θ _ n E _).trans (congrArg (Alg.run (s.oracle ω)) (s.learn_of_done θ h 1) :)

theorem Scene.mul_Pr_not_done_le (hθ : 0 ≤ θ) (n : ℕ) {E : Part Y} (hE : ∀ ω, E.Agrees (s.oracle ω)) :
    θ * n * Pr (fun ω => ¬ s.Done θ (s.history θ n E ω).1 (s.history θ n E ω).2) ≤
      𝔼 ω, s.found (s.history θ n E ω).2 ω := by
  induction n with
  | zero => simpa [Scene.found] using expect_nonneg fun ω _ => Nat.cast_nonneg _
  | succ n ih =>
    have mono : Pr (fun ω => ¬ s.Done θ (s.history θ (n + 1) E ω).1 (s.history θ (n + 1) E ω).2) ≤ _ :=
      Pr_mono fun ω => mt fun h => (s.done_succ θ h).symm ▸ h
    have := mul_le_mul_of_nonneg_left mono (show 0 ≤ θ * (n + 1 : ℕ) by positivity)
    have := s.expect_found_succ θ n hE
    push_cast at *
    linarith

/-- The learner rarely runs out of queries. -/
theorem Scene.Pr_not_done (hθ : 0 < θ) {n q : ℕ} (hn : 0 < n) (hq : ∀ ω, (s.asked ω).card ≤ q) {E : Part Y}
    (hE : ∀ ω, E.Agrees (s.oracle ω)) :
    Pr (fun ω => ¬ s.Done θ (s.history θ n E ω).1 (s.history θ n E ω).2) ≤ q / (θ * n) := by
  rw [le_div_iff₀' (by positivity)]
  refine (s.mul_Pr_not_done_le θ hθ.le n hE).trans ?_
  cases isEmpty_or_nonempty Ω
  · simp
  · exact expect_le univ_nonempty fun ω _ => Nat.cast_le.2 ((card_le_card inter_subset_left).trans (hq ω))

/-- Once the learner is done, a small set chosen from its history is unlikely to hold a queried point that was not learned. -/
theorem Scene.Pr_meets (hθ : 0 ≤ θ) (n : ℕ) {E : Part Y} (hE : ∀ ω, E.Agrees (s.oracle ω))
    (Z : M × Part Y → Finset X) {k : ℕ} (hZ : ∀ t, (Z t \ t.2.dom).card ≤ k) :
    Pr (fun ω => s.Done θ (s.history θ n E ω).1 (s.history θ n E ω).2 ∧
      ¬ Disjoint (Z (s.history θ n E ω)) (s.asked ω \ (s.history θ n E ω).2.dom)) ≤ k * θ := by
  refine le_trans (Pr_mono fun ω h => ⟨h.1, ?_⟩) (OneRound.Pr_meets (s.history θ n E) s.asked
    (fun t => s.Done θ t.1 t.2) (fun t => Z t \ t.2.dom) k θ hθ hZ fun ω hd x hx => ?_)
  · rw [s.fibre_history θ n hE]
    exact le_of_not_ge fun h => hd x ⟨by simpa [Part.dom] using (mem_sdiff.1 hx).2, h⟩
  · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h.2
    exact not_disjoint_iff.2 ⟨x, mem_sdiff.2 ⟨hx, (mem_sdiff.1 hx').2⟩, (mem_sdiff.1 hx').1⟩

end OneRound
