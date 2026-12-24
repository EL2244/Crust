import OneRound.Learner

/-! A small experiment that pins down the meaning of the definitions in Oracle.lean and Learner.lean. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Pins

/-- The oracle has the value `a` at `true` and `b` at `false`. The point `true` is always queried, and `false` if `a`.
The learner observes `a` if `shown`. -/
noncomputable def scene (shown : Bool) : Scene (fun _ : Bool => Bool) (Bool × Bool) Bool where
  oracle | (a, b) => fun x => if x then a else b
  seen | (a, _) => shown && a
  asked | (a, _) => if a then {true, false} else {true}

/-- The pairs learned at `true` and at `false`. -/
def pairs (a b : Option Bool) : Part fun _ : Bool => Bool := fun x => if x then a else b

theorem fits_scene (shown m : Bool) (a b : Option Bool) (ω : Bool × Bool) : ω ∈ (scene shown).fits m (pairs a b) ↔
    (shown && ω.1) = m ∧ (∀ y ∈ a, ω.1 = y) ∧ ∀ y ∈ b, ω.2 = y := by
  simp [Scene.fits, scene, pairs, Part.Agrees, and_comm]

theorem heavy_true (θ : ℝ) (a : Option Bool) : (scene false).Heavy θ false (pairs a none) true ↔ a = none ∧ θ ≤ 1 := by
  rcases a with _ | _ | _ <;>
    simp only [Scene.Heavy, Scene.fits, expect_eq_sum_div_card, card_filter, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool] <;> norm_num [scene, pairs, Part.Agrees, (Option.some_ne_none _).symm]

theorem heavy_false (θ : ℝ) (shown m : Bool) (a b : Option Bool) (p : ℝ)
    (h : (shown, m, a, p) ∈ [(false, false, none, 1 / 2), (false, false, some true, 1), (false, false, some false, 0),
      (true, true, none, 1), (true, false, none, 0)]) (hb : b = none) :
    (scene shown).Heavy θ m (pairs a b) false ↔ θ ≤ p := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> subst hb <;>
    simp only [Scene.Heavy, Scene.fits, expect_eq_sum_div_card, card_filter, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool] <;> norm_num [scene, pairs, Part.Agrees, (Option.some_ne_none _).symm]

/-- With `θ = 3 / 4` the learner asks at `true`, and at `false` only if the answer was `true`. -/
theorem history_scene (a b : Bool) (n : ℕ) : (scene false).history (3 / 4) n (pairs none none) (a, b) =
    (false, pairs (if 1 ≤ n then some a else none) (if 2 ≤ n ∧ a then some b else none)) := by
  have step {E} (x) (h : ∀ z, (scene false).Heavy (3 / 4) false E z ↔ z = x) (n) :
      (scene false).learn (3 / 4) false (n + 1) E =
        .ask x fun y => (scene false).learn (3 / 4) false n (Function.update E x (some y)) := by
    have ex : ∃ z, (scene false).Heavy (3 / 4) false E z := ⟨x, (h x).2 rfl⟩
    rw [Scene.learn, dite_eq_left ex, (h _).1 ex.choose_spec]
    congr!
  have stop {E} (h : ∀ z, ¬ (scene false).Heavy (3 / 4) false E z) (n) : (scene false).learn (3 / 4) false n E = .ret E := by
    cases n <;> simp [Scene.learn, h]
  have first : ∀ z, (scene false).Heavy (3 / 4) false (pairs none none) z ↔ z = true := by
    simp [heavy_true, heavy_false _ false false none none (1 / 2)]; norm_num
  have second : ∀ z, (scene false).Heavy (3 / 4) false (pairs (some true) none) z ↔ z = false := by
    simp [heavy_true, heavy_false _ false false (some true) none 1]; norm_num
  have none_left : ∀ z, ¬ (scene false).Heavy (3 / 4) false (pairs (some false) none) z := by
    simp [heavy_true, heavy_false _ false false (some false) none 0]
  have all (b z) : ¬ (scene false).Heavy (3 / 4) false (pairs (some true) (some b)) z := by
    cases z <;> simp [Scene.Heavy, pairs]
  have set₁ (y : Bool) : Function.update (pairs none none) true (some y) = pairs (some y) none := by
    funext x; cases x <;> rfl
  have set₂ (y : Bool) : Function.update (pairs (some true) none) false (some y) = pairs (some true) (some y) := by
    funext x; cases x <;> rfl
  have seen : (scene false).seen (a, b) = false := rfl
  have at_true : (scene false).oracle (a, b) true = a := rfl
  have at_false : (scene false).oracle (a, b) false = b := rfl
  have zero (E) : (scene false).learn (3 / 4) false 0 E = .ret E := rfl
  rcases n with _ | _ | n <;> cases a <;> simp [Scene.history, seen, at_true, at_false, zero, step _ first,
    step _ second, stop none_left, stop (all _), set₁, set₂, Alg.run]

theorem done_scene (a : Bool) : (scene false).Done (3 / 4) false (pairs (some a) none) ↔ a = false := by
  cases a <;> norm_num [Scene.Done, heavy_true, heavy_false _ false false (some true) none 1,
    heavy_false _ false false (some false) none 0, Option.some_ne_none]

theorem fill_pairs (a : Bool) (R) : (pairs (some a) none).fill R = fun x => if x then a else R false := by
  funext x; cases x <;> rfl

theorem dom_pairs (a : Bool) : (pairs (some a) none).dom = {true} := by
  ext x; cases x <;> simp [Part.dom, pairs]

/-- The points read depend on the answers, and they are determined by the values of the oracle on them. -/
theorem queried_bind (O : Bool → Bool) :
    ((Alg.ask true .ret).bind fun y => if y then .ask false .ret else .ret y : Alg (fun _ => Bool) Bool).queried O =
      if O true then {true, false} else {true} := by
  ext x; cases h : O true <;> simp [Alg.bind, Alg.queried, h]

theorem stopping_read : Stopping fun O : Bool → Bool => if O true then {true, false} else {true} :=
  fun O O' h => by simp only [h true (by dsimp only; split_ifs <;> simp)]

theorem not_stopping : ¬ Stopping fun O : Bool → Bool => if O true then {false} else ∅ :=
  fun h => by simpa using h (fun _ => false) (fun _ => true) (by simp)

/-! ### An oracle that tells nothing -/

section Blank

variable {X Ω : Type} [Fintype X] [Fintype Ω] (s : Scene (fun _ : X => Unit) Ω Unit) (θ : ℝ)

/-- The points that are queried with probability `θ` or more. -/
noncomputable def likely : Finset X := univ.filter fun x => θ ≤ Pr fun ω => x ∈ s.asked ω

omit [Fintype X] in
theorem fits_blank (m) (E) : s.fits m E = univ := by
  simp [Scene.fits, Part.Agrees]

/-- If the oracle has one value and nothing is observed, the heavy points are the likely points that were not learned. -/
theorem heavy_blank (m) (E) (x) : s.Heavy θ m E x ↔ x ∈ likely s θ \ E.dom := by
  simp [Scene.Heavy, fits_blank, expect_indicator, likely, Part.dom, and_comm]

theorem done_blank (m) (E) : s.Done θ m E ↔ likely s θ ⊆ E.dom := by
  simp [Scene.Done, heavy_blank, subset_iff]

/-- The learner adds one likely point with each query, until its queries or these points run out. -/
theorem card_learn (m) (n : ℕ) (E) (O) :
    #((s.learn θ m n E).run O).dom = min (#E.dom + n) #(E.dom ∪ likely s θ) := by
  induction n generalizing E with
  | zero => simp [Scene.learn, Alg.run, card_le_card subset_union_left]
  | succ n ih =>
    obtain hd | ⟨x, hx, ha⟩ := s.done_or_asks θ m E
    · simp [s.learn_of_done θ hd, Alg.run, union_eq_left.2 ((done_blank ..).1 hd)]
    · obtain ⟨likely, new⟩ := mem_sdiff.1 ((heavy_blank ..).1 hx)
      rw [ha, Alg.run, ih, Part.dom_update, card_insert_of_notMem new, insert_union,
        insert_eq_of_mem (mem_union_right _ likely), add_right_comm, add_assoc]

/-- Each outcome queries a point of its own. -/
def pick (X : Type) : Scene (fun _ : X => Unit) X Unit := ⟨fun _ _ => (), fun _ => (), fun ω => {ω}⟩

theorem likely_pick [Nonempty X] : likely (pick X) θ = if θ ≤ 1 / Fintype.card X then univ else ∅ := by
  have (x : X) : Pr (fun ω => x ∈ (pick X).asked ω) = 1 / Fintype.card X := by
    simp [Pr_eq_card, pick, filter_eq]
  ext
  rw [likely, mem_filter, this]
  split_ifs with h <;> simp only [h, mem_univ, notMem_empty, and_self, and_false]

/-- The bound `q / (θ n)` is close: with `q = 1` and `θ = 1 / N` for `N` points, no learner is done after fewer than
`N` queries. -/
theorem pick_not_done [Nonempty X] {n : ℕ} (h : n < Fintype.card X) :
    let t := (pick X).history (1 / Fintype.card X) n fun _ => none
    Pr (fun ω => ¬ (pick X).Done (1 / Fintype.card X) (t ω).1 (t ω).2) = 1 := by
  refine (expect_congr rfl fun ω _ => ite_eq_left fun done => ?_).trans (Fintype.expect_const _)
  have := card_le_card ((done_blank ..).1 done)
  rw [Scene.history, card_learn, likely_pick] at this
  simp [Part.dom] at this
  omega

/-- The bound `k θ` is close: for `θ` above `1 / N` the learner asks nothing, and `k` points hold the queried one with
probability `k / N`. -/
theorem pick_meets [Nonempty X] (h : 1 / Fintype.card X < θ) (n : ℕ) (Z : Finset X) :
    let t := (pick X).history θ n fun _ => none
    Pr (fun ω => (pick X).Done θ (t ω).1 (t ω).2 ∧ ¬ Disjoint Z ((pick X).asked ω \ (t ω).2.dom)) = #Z / Fintype.card X := by
  have done (E) : (pick X).Done θ () E := by simp [done_blank, likely_pick, -one_div, h.not_ge]
  simp only [Scene.history, Scene.learn_of_done _ _ (done _), done]
  simp [Pr_eq_card, pick, Alg.run, Part.dom]

end Blank

/-! ### Two hypotheses that are needed -/

/-- From pairs that fit only half of the outcomes, the learner is done for `θ = 1 / 4` and one point is met with
probability `1 / 2`. -/
theorem meets_of_not_agrees : let t := (scene false).history (1 / 4) 0 (pairs (some false) none)
    Pr (fun ω => (scene false).Done (1 / 4) (t ω).1 (t ω).2 ∧
      ¬ Disjoint {false} ((scene false).asked ω \ (t ω).2.dom)) = 1 / 2 := by
  have done : (scene false).Done (1 / 4) false (pairs (some false) none) := by
    norm_num [Scene.Done, heavy_true, heavy_false _ false false (some false) none 0, Option.some_ne_none]
  have t (ω) : (scene false).history (1 / 4) 0 (pairs (some false) none) ω = (false, pairs (some false) none) := rfl
  simp only [t, done, dom_pairs, Pr_prod]
  simp [Pr, scene, expect_eq_sum_div_card]

/-- A value that is kept only if it is `false` is `true` with probability `1 / 2` before and `1 / 4` afterwards. -/
theorem redraw_of_not_stopping : let S (O : Unit → Bool) : Finset Unit := if O () then ∅ else {()}
    ¬ Stopping S ∧ 𝔼 O : Unit → Bool, (if O () then (1 : ℝ) else 0) = 1 / 2 ∧
      𝔼 O, 𝔼 R, (if (S O).piecewise O R () then (1 : ℝ) else 0) = 1 / 4 := by
  have (f : (Unit → Bool) → ℝ) : 𝔼 O, f O = (f (fun _ => true) + f fun _ => false) / 2 := by
    refine (expect_equiv (t := univ) (g := fun b => f fun _ => b) (Equiv.funUnique Unit Bool) (by simp) fun _ _ => rfl).trans ?_
    simp [expect_eq_sum_div_card]
  exact ⟨fun h => by simpa using h (fun _ => true) (fun _ => false) (by simp), by norm_num [this], by norm_num [this]⟩

end OneRound.Pins
