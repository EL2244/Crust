import OneRound.Attack
import OneRound.Pins
import OneRound.LearnerPins

/-! Small protocols that pin down the definitions under the statements of Split.lean, Honest.lean and Attack.lean. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Pins.Split

open OneRound.Split

variable {X B C : Type} (q e : ℕ)

/-! ### Parameters and queries -/

theorem parameters : (ν 3 5 = 900 ∧ μ 3 5 = 67725 ∧ θ 3 5 = 1 / 30 ∧ η 3 5 = 1 / 4515) ∧
    ν 7 1 = 196 ∧ μ 7 1 = 1421 ∧ θ 7 1 = 1 / 14 ∧ η 7 1 = 1 / 203 := by
  norm_num [ν, μ, θ, η]

/-- Each algorithm asks a given number of times, and only if all its inputs are `true`. -/
def busy (x : X) (a b c d : ℕ) : Split (fun _ : X => Unit) Bool Unit Bool Bool Bool Bool where
  U := Bool
  V := Bool
  M₁ := Bool
  R₁ := Bool
  St₂ := Bool
  setup pw r := asks x false (if pw && r then a else 0)
  key _ := ()
  pub := id
  st₂ := id
  first pw pub r := asks x false (if pw && pub && r then b else 0)
  msg₁ := id
  part₁ u m r := asks x false (if u && m && r then c else 0)
  rest st v reply r := asks x none (if st && v && reply && r then d else 0)

/-- The bound holds for each of the four algorithms, on its worst input. -/
theorem busy_queries (x : X) (a b c d : ℕ) : (busy x a b c d).Queries q ↔ a ≤ q ∧ b ≤ q ∧ c ≤ q ∧ d ≤ q := by
  refine ⟨fun h => ⟨(asks_queries ..).1 (h.setup true true), (asks_queries ..).1 (h.first true true true),
    (asks_queries ..).1 (h.part₁ true true true), (asks_queries ..).1 (h.rest true true true true)⟩,
    fun h => ⟨?_, ?_, ?_, ?_⟩⟩ <;> intros <;> refine (asks_queries ..).2 ?_ <;> split_ifs <;> omega

/-! ### Who receives what, and on which oracle -/

section Probe

variable (x₁ x₂ : X) (out : B → B × B × C → (B × C) × B × C × B → C → B → Option C)

/-- A password is a pair of points. The set-up reads the first and publishes its value, the first move reads the second
and sends its value, and the two parts read `x₁` and `x₂`. The key is the coin of the set-up, which the second part
does not hold. Each passes on all that it has, and the output is `out`. -/
@[reducible] def probe : Split (fun _ : X => B) (X × X) C B C C C where
  U := B × C
  V := B × B × C
  M₁ := B
  R₁ := (B × C) × B × C × B
  St₂ := B
  setup pw c := .ask pw.1 fun y => .ret (y, c)
  key u := u.2
  pub u := u.1
  st₂ u := u.1
  first pw pub c := .ask pw.2 fun y => .ret (pub, y, c)
  msg₁ v := v.2.1
  part₁ u m c := .ask x₁ fun y => .ret (u, m, c, y)
  rest st v r c := .ask x₂ fun y => .ret (out st v r c y)

variable (pw pw₀ : X × X) (O R : X → B) (cu cv c₁ c₂ : C)

theorem probe_recovers : (probe x₁ x₂ out).Recovers pw (O, cu, cv, c₁, c₂) ↔
    out (O pw.1) (O pw.1, O pw.2, cv) ((O pw.1, cu), O pw.2, c₁, O x₁) c₂ (O x₂) = some cu := Iff.rfl

/-- The set-up is on `pw` and the first move on `pw₀`. -/
theorem probe_finds (cand) : (probe x₁ x₂ out).Finds cand pw pw₀ ((cv, R, c₂), O, cu, c₁) ↔
    (cand (O pw.1) (O pw.1) cv ((O pw.1, cu), O pw₀.2, c₁, O x₁) R c₂).run O = some cu := Iff.rfl

theorem probe_scene₁ : let s := (probe x₁ x₂ out).scene₁ pw
    s.oracle (cu, O) = O ∧ s.seen (cu, O) = O pw.1 ∧ s.asked (cu, O) = {pw.1} := ⟨rfl, rfl, rfl⟩

/-- In phase 2 the bit selects the password, and the pairs of phase 1 take precedence over the oracle. -/
theorem probe_scene₂ (pub E₀) : let s := (probe x₁ x₂ out).scene₂ pw pw₀ pub E₀
    (∀ β, s.oracle (β, cv, R) = E₀.fill R) ∧ s.seen (true, cv, R) = E₀.fill R pw.2 ∧
      s.seen (false, cv, R) = E₀.fill R pw₀.2 ∧ s.asked (true, cv, R) = {pw.2} ∧ s.asked (false, cv, R) = {pw₀.2} :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

variable [Fintype X] [Fintype B] [Fintype C] (τ : (probe x₁ x₂ out).Transcript)

/-- The learner is shown the public value of the set-up on `α` and the message on `β`. -/
theorem probe_W (α β : X × X) : let τ := (probe x₁ x₂ out).W q e pw pw₀ α β (O, cu, cv)
    τ.pub = O α.1 ∧ τ.m₁ = O β.2 := by
  simp only [W, learner, Alg.run_bind]
  exact ⟨rfl, rfl⟩

theorem probe_views : (cv, R) ∈ (probe x₁ x₂ out).views pw pw₀ τ ↔
    τ.E₀.fill R pw.2 = τ.m₁ ∧ τ.E.Agrees (τ.E₀.fill R) := by
  simp only [views, Scene.fits, mem_filter, mem_univ, true_and]
  rfl

/-- The first part runs on `U ∪ E ∪ R'` and the second on `U ∪ E ∪ V ∪ R'`, for the views `U` and `V` on `O` and `R`.
The point of the set-up is learned in phase 1, or met neither by `V` nor by phase 2. -/
theorem probe_succeeds (R' : X → B) : (probe x₁ x₂ out).Succeeds q e pw pw₀ τ (cu, O) (cv, R) (R', c₁, c₂) ↔
    (probe x₁ x₂ out).Done q e pw pw₀ τ ∧ (τ.E₀.fill R pw.2 = τ.m₁ ∧ τ.E.Agrees (τ.E₀.fill R)) ∧
      (pw.1 ∉ τ.E₀.dom → pw.1 ≠ pw.2 ∧ pw.1 ∉ τ.E.dom) ∧
      out (O pw.1) (τ.pub, τ.E₀.fill R pw.2, cv)
        ((O pw.1, cu), τ.m₁, c₁, if x₁ = pw.1 ∨ x₁ ∈ τ.E₀.dom then O x₁ else τ.E.fill R' x₁) c₂
        (if x₂ = pw.1 ∨ x₂ ∈ τ.E₀.dom then O x₂ else if x₂ = pw.2 ∨ x₂ ∈ τ.E.dom then τ.E₀.fill R x₂ else R' x₂) = some cu := by
  simp only [Succeeds, probe_views]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · by_cases h : pw.1 ∈ τ.E₀.dom <;> simp [Alg.queried, disjoint_left, h, eq_comm]
  · simp [Alg.queried, Alg.run, piecewise]

/-- The view of the set-up fits the pairs of phase 1, and the view of the first move fits all pairs. -/
theorem probe_g : (probe x₁ x₂ out).g q e pw pw₀ τ =
    𝔼 u : C × (X → B) with u.2 pw.1 = τ.pub ∧ τ.E₀.Agrees u.2,
      𝔼 v : C × (X → B) with τ.E₀.fill v.2 pw.2 = τ.m₁ ∧ τ.E.Agrees (τ.E₀.fill v.2),
        Pr ((probe x₁ x₂ out).Succeeds q e pw pw₀ τ u v) := by
  refine expect_congr (by ext; simp only [Scene.fits, mem_filter]; rfl) fun u _ => expect_congr ?_ fun _ _ => rfl
  ext v
  simpa using probe_views x₁ x₂ out pw pw₀ v.2 v.1 τ

end Probe

/-! ### Thresholds and budgets of the two phases -/

section Reads

/-- Asks at the points of a list. -/
def askAll : List X → Alg (fun _ : X => Unit) Unit
  | [] => .ret ()
  | x :: l => .ask x fun _ => askAll l

theorem queried_askAll (O) (l : List X) : (askAll l).queried O = l.toFinset := by
  induction l <;> simp [askAll, Alg.queried, *]

/-- A password names, for each coin, the points that the set-up and the first move read. Nothing is shown, and every
recovery returns the key. -/
@[reducible] def reads (X C : Type) : Split (fun _ : X => Unit) (C → List X) Unit Unit C Unit Unit where
  U := Unit
  V := Unit
  M₁ := Unit
  R₁ := Unit
  St₂ := Unit
  setup pw c := askAll (pw c)
  key := id
  pub := id
  st₂ := id
  first pw _ c := askAll (pw c)
  msg₁ := id
  part₁ _ _ _ := .ret ()
  rest _ _ _ _ := .ret (some ())

variable [Fintype X] [Fintype C] (pw pw₀ : C → List X)

/-- The points that are read on `pw` with probability `η` or more. -/
noncomputable def heavy₁ : Finset X := univ.filter fun x => η q e ≤ Pr fun c => x ∈ pw c

/-- The points that are read with probability `θ` or more, on `pw` or `pw₀` by a fair bit. -/
noncomputable def heavy₂ : Finset X :=
  univ.filter fun x => θ q e ≤ ((Pr fun c => x ∈ pw c) + Pr fun c => x ∈ pw₀ c) / 2

theorem likely₁ : likely ((reads X C).scene₁ pw) (η q e) = heavy₁ q e pw := by
  refine filter_congr fun x _ => ?_
  rw [← Pr_marginal (.refl (C × Oracle fun _ : X => Unit)) fun c => x ∈ pw c]
  simp [scene₁, queried_askAll]

theorem likely₂ (pub E₀) : likely ((reads X C).scene₂ pw pw₀ pub E₀) (θ q e) = heavy₂ q e pw pw₀ := by
  refine filter_congr fun x _ => ?_
  rw [← Pr_marginal (.refl (C × Oracle fun _ : X => Unit)) fun c => x ∈ pw c,
    ← Pr_marginal (.refl (C × Oracle fun _ : X => Unit)) fun c => x ∈ pw₀ c, Pr_prod (A := Bool), expect_eq_sum_div_card]
  simp [scene₂, queried_askAll]

theorem reads_done (τ) : (reads X C).Done q e pw pw₀ τ ↔ heavy₁ q e pw ⊆ τ.E₀.dom ∧ heavy₂ q e pw pw₀ ⊆ τ.E.dom := by
  simp only [Done, done_blank, likely₁, likely₂]

/-- Phase 1 learns heavy points with at most `μ` queries, and phase 2 goes on from them with at most `ν`, whatever the
passwords of the set-up and the first move are. -/
theorem reads_W (α β w) : let τ := (reads X C).W q e pw pw₀ α β w
    #τ.E₀.dom = min (μ q e) #(heavy₁ q e pw) ∧
      #τ.E.dom = min (#τ.E₀.dom + ν q e) #(τ.E₀.dom ∪ heavy₂ q e pw pw₀) := by
  simp only [W, learner, Alg.run_bind, Alg.run]
  exact ⟨(card_learn ..).trans (by simp [likely₁, Part.dom]), (card_learn ..).trans (by rw [likely₂])⟩

/-- `g` draws the coins of the two views independently. -/
theorem reads_g (τ) : (reads X C).g q e pw pw₀ τ = if (reads X C).Done q e pw pw₀ τ then
    𝔼 cu, 𝔼 cv, if Disjoint ((pw cv).toFinset ∪ τ.E.dom) ((pw cu).toFinset \ τ.E₀.dom) then 1 else 0 else 0 := by
  have views : (reads X C).views pw pw₀ τ = univ := by simp [views, fits_blank]
  have succeeds (u v r) : (reads X C).Succeeds q e pw pw₀ τ u v r ↔ (reads X C).Done q e pw pw₀ τ ∧
      Disjoint ((pw v.1).toFinset ∪ τ.E.dom) ((pw u.1).toFinset \ τ.E₀.dom) := by
    simp [Succeeds, views, queried_askAll, Alg.run, union_sdiff_right]
  rw [g, views, fits_blank]
  split_ifs with h <;> simp [Pr, succeeds, h, expect_prod]

end Reads

/-! ### Conditioning on the transcript -/

/-- No queries. The set-up and the first move show the value of the password on their coins, and a recovery returns the
key if the two coins are equal. -/
@[reducible] def shows (X : Type) : Split (fun _ : X => Unit) (Bool → Bool) Bool Bool Bool Unit Unit where
  U := Bool × Bool
  V := Bool × Bool
  M₁ := Bool
  R₁ := Unit
  St₂ := Unit
  setup pw c := .ret (c, pw c)
  key u := u.1
  pub u := u.2
  st₂ _ := ()
  first pw _ c := .ret (c, pw c)
  msg₁ v := v.2
  part₁ _ _ _ := .ret ()
  rest _ v _ _ := .ret (some v.1)

/-- Both views are on `pw` and fit the transcript, and `g` is 0 if there is none. -/
theorem shows_g [Fintype X] [IsEmpty X] (pw₀) (a b : Bool) (E₀ E) :
    (shows X).g q e id pw₀ ⟨a, E₀, b, E⟩ = (if a = b then 1 else 0) ∧
      (shows X).g q e (fun _ => true) pw₀ ⟨a, E₀, b, E⟩ = if a ∧ b then 1 / 2 else 0 := by
  have done (pw τ) : (shows X).Done q e pw pw₀ τ := ⟨isEmptyElim, isEmptyElim⟩
  have succeeds (pw τ u v r) : (shows X).Succeeds q e pw pw₀ τ u v r ↔ v ∈ (shows X).views pw pw₀ τ ∧ v.1 = u.1 := by
    simp [Succeeds, done, Alg.run, Alg.queried]
  have fits (pw) : ((shows X).scene₁ pw).fits a E₀ = univ.filter fun u => pw u.1 = a := by
    ext; simp [Scene.fits, scene₁, Alg.run, Part.Agrees]
  have views (pw) : (shows X).views pw pw₀ ⟨a, E₀, b, E⟩ = univ.filter fun v => pw v.1 = b := by
    ext; simp [views, Scene.fits, scene₂, Alg.run, Part.Agrees]
  simp only [g, Pr, succeeds, fits, views, expect_eq_sum_div_card, card_filter, sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a <;> cases b <;> norm_num

/-- On two passwords that show different constants, the mean of `g` is the probability of a recovery if the first move
is on `pw`, and 0 if it is on `pw₀`. -/
theorem shows_means [Fintype X] [IsEmpty X] : let pw := fun _ => true; let pw₀ := fun _ => false
    Pr ((shows X).Recovers pw) = 1 / 2 ∧ 𝔼 w, (shows X).g q e pw pw₀ ((shows X).W q e pw pw₀ pw pw w) = 1 / 2 ∧
      𝔼 w, (shows X).g q e pw pw₀ ((shows X).W q e pw pw₀ pw pw₀ w) = 0 := by
  simp only [W, learner, Alg.run_bind, Alg.run, (shows_g ..).2]
  simp [Pr, Recovers, Alg.run, expect_prod]

end OneRound.Pins.Split
