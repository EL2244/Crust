import NistP.Formulas.Levels.Round

/-!
# Trees of sums, one denominator a level

The sum of a list of points over one denominator: neighbours are added in pairs, a point left over is
brought along, and the next level does the same with the results. A zero difference on any level
makes the last denominator zero, and nothing else does.
-/
namespace NistP

/-- Neighbours in pairs, and what is left over (one element or none). -/
def pairUp {α : Type*} : List α → List (α × α) × List α
  | x :: y :: t => let r := pairUp t; ((x, y) :: r.1, r.2)
  | t => ([], t)

section
variable {R : Type*} [CommRing R]

/-- One level on numbers: the new denominator and the new list. -/
def treeLevel (s : R × List (Co R)) : R × List (Co R) :=
  let u := pairUp s.2
  let r := round (u.1.map fun x => Job.add x.1 x.2)
  let W := 4 * r.2 ^ 2
  (s.1 * (2 * r.2), r.1.flatten ++ u.2.map (Co.lift W (W * r.2)))

end

section
variable {G : Type*} [AddCommGroup G]

/-- One level on points. -/
def ptLevel (ps : List G) : List G :=
  (pairUp ps).1.map (fun x => x.1 + x.2) ++ (pairUp ps).2

/-- No pair of this level has equal or opposite points. -/
def LevelOk (ps : List G) : Prop := ∀ x ∈ (pairUp ps).1, x.1 - x.2 ≠ 0 ∧ x.1 + x.2 ≠ 0

/-- No pair of the first `n` levels has equal or opposite points. -/
def TreeOk (n : ℕ) (ps : List G) : Prop := ∀ k < n, LevelOk (ptLevel^[k] ps)

theorem ptLevel_sum (ps : List G) : (ptLevel ps).sum = ps.sum := by
  unfold ptLevel
  induction ps using pairUp.induct with
  | case1 x y t ih =>
    simp only [pairUp, List.map_cons, List.cons_append, List.sum_cons, ih, add_assoc]
  | case2 t h => rw [pairUp.eq_2 _ h]; simp

theorem ptLevel_iterate_sum (n : ℕ) (ps : List G) : (ptLevel^[n] ps).sum = ps.sum := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, ptLevel_sum]

theorem treeOk_succ (n : ℕ) (ps : List G) :
    TreeOk (n + 1) ps ↔ LevelOk ps ∧ TreeOk n (ptLevel ps) := by
  simp only [TreeOk, Nat.forall_lt_succ_left, Function.iterate_succ_apply, Function.iterate_zero,
    id]

end

theorem pairUp_forall₂ {α β : Type*} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) :
    List.Forall₂ (fun x y => r x.1 y.1 ∧ r x.2 y.2) (pairUp xs).1 (pairUp ys).1 ∧
      List.Forall₂ r (pairUp xs).2 (pairUp ys).2 := by
  induction xs using pairUp.induct generalizing ys with
  | case1 x y t ih =>
    cases h with
    | cons h₁ h =>
      cases h with
      | cons h₂ h => exact ⟨.cons ⟨h₁, h₂⟩ (ih h).1, (ih h).2⟩
  | case2 t ht =>
    cases h with
    | nil => exact ⟨.nil, .nil⟩
    | cons h₁ h =>
      cases h with
      | nil => exact ⟨.nil, .cons h₁ .nil⟩
      | cons _ _ => exact absurd rfl (ht _ _ _)

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

omit [DecidableEq F] in
private theorem holds_of_pairs {f : F} {xs : List (Pt a b × Pt a b)} {ys : List (Co F × Co F)}
    (h : List.Forall₂ (fun x y => CoOver f x.1 y.1 ∧ CoOver f x.2 y.2) xs ys) :
    List.Forall₂ (Job.Holds f) (xs.map fun x => PtJob.add x.1 x.2)
      (ys.map fun x => Job.add x.1 x.2) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (.add h.1 h.2) ih

theorem treeLevel_ne_zero_iff (h2 : (2 : F) ≠ 0) {f : F} {ps : List (Pt a b)} {cs : List (Co F)}
    (h : List.Forall₂ (CoOver f) ps cs) : (treeLevel (f, cs)).1 ≠ 0 ↔ f ≠ 0 ∧ LevelOk ps := by
  simp only [treeLevel, mul_ne_zero_iff]
  refine and_congr_right fun hf => ?_
  rw [round_ne_zero_iff hf (holds_of_pairs (pairUp_forall₂ h).1)]
  simp only [List.forall_mem_map, PtJob.Ok, LevelOk, ne_eq, h2, not_false_eq_true, true_and]

theorem treeLevel_correct (h2 : (2 : F) ≠ 0) {f : F} {ps : List (Pt a b)} {cs : List (Co F)}
    (h : List.Forall₂ (CoOver f) ps cs) (hf : (treeLevel (f, cs)).1 ≠ 0) :
    List.Forall₂ (CoOver (treeLevel (f, cs)).1) (ptLevel ps) (treeLevel (f, cs)).2 := by
  obtain ⟨h₁, h₂⟩ := pairUp_forall₂ h
  have hr := round_correct h2 (holds_of_pairs h₁) hf
  simp only [treeLevel, ptLevel]
  refine List.rel_append ?_ ?_
  · generalize round ((pairUp cs).1.map fun x => Job.add x.1 x.2) = r at hr ⊢
    generalize r.1 = o at hr ⊢
    generalize f * (2 * r.2) = f' at hr ⊢
    clear h₁
    generalize (pairUp ps).1 = xs at hr ⊢
    induction xs generalizing o with
    | nil => cases hr; exact .nil
    | cons x xs ih =>
      cases hr with
      | cons h₀ hr => exact List.rel_append h₀ (ih _ hr)
  · rw [List.forall₂_map_right_iff]
    exact h₂.imp fun P p hp => hp.lift _

omit [DecidableEq F] in
private theorem den_ne_zero (n : ℕ) (s : F × List (Co F)) (h : (treeLevel^[n] s).1 ≠ 0) :
    s.1 ≠ 0 := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    have := ih _ (by rwa [Function.iterate_succ_apply] at h)
    exact left_ne_zero_of_mul this

/-- STATUS: After `n` levels of a tree of sums over common denominators, for a list of any length: if the last
denominator is nonzero, the numbers stand for the points that pairwise addition gives. -/
theorem tree_correct (h2 : (2 : F) ≠ 0) (n : ℕ) {f : F} {ps : List (Pt a b)} {cs : List (Co F)}
    (h : List.Forall₂ (CoOver f) ps cs) (hf : (treeLevel^[n] (f, cs)).1 ≠ 0) :
    List.Forall₂ (CoOver (treeLevel^[n] (f, cs)).1) (ptLevel^[n] ps) (treeLevel^[n] (f, cs)).2 := by
  induction n generalizing f ps cs with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply] at hf ⊢
    exact ih (treeLevel_correct h2 h (den_ne_zero n _ hf)) hf

/-- STATUS: The last denominator of a tree is nonzero exactly if the first one is and no pair on any level
has equal or opposite points. -/
theorem tree_ne_zero_iff (h2 : (2 : F) ≠ 0) (n : ℕ) {f : F} {ps : List (Pt a b)} {cs : List (Co F)}
    (h : List.Forall₂ (CoOver f) ps cs) :
    (treeLevel^[n] (f, cs)).1 ≠ 0 ↔ f ≠ 0 ∧ TreeOk n ps := by
  induction n generalizing f ps cs with
  | zero => simp [TreeOk]
  | succ n ih =>
    simp only [Function.iterate_succ_apply, treeOk_succ]
    constructor
    · intro hf
      have h1 := den_ne_zero n _ hf
      have h3 := (treeLevel_ne_zero_iff h2 h).1 h1
      exact ⟨h3.1, h3.2, ((ih (treeLevel_correct h2 h h1)).1 hf).2⟩
    · rintro ⟨hf, h₁, h₃⟩
      have h1 := (treeLevel_ne_zero_iff h2 h).2 ⟨hf, h₁⟩
      exact (ih (treeLevel_correct h2 h h1)).2 ⟨h1, h₃⟩

/-- STATUS: If a tree ends with one point over a nonzero denominator, that point is the sum of the list. -/
theorem tree_sum (h2 : (2 : F) ≠ 0) (n : ℕ) {f f' : F} {ps : List (Pt a b)} {cs : List (Co F)}
    {c : Co F} (h : List.Forall₂ (CoOver f) ps cs) (e : treeLevel^[n] (f, cs) = (f', [c]))
    (hf : f' ≠ 0) : CoOver f' ps.sum c := by
  have := tree_correct h2 n h (by rwa [e])
  rw [e] at this
  have hs := ptLevel_iterate_sum n ps
  generalize ptLevel^[n] ps = qs at this hs
  cases this with
  | cons h₀ hn => cases hn; rw [← hs]; simpa using h₀

/-- On `y^2 = x^3 + 17`, three points take two levels: `(-2, 3) + (-1, 4) = (4, -9)`, then
`(4, -9) + (2, 5) = (43, 282)`. -/
example : treeLevel^[2] ((1 : ℤ), [(-2, 6), (-1, 8), (2, 10)]) =
    (-32, [(43 * (-32) ^ 2, 2 * 282 * (-32) ^ 3)]) := by decide

end NistP
