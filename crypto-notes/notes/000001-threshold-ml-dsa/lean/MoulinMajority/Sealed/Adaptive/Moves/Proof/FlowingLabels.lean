import MoulinMajority.Sealed.Adaptive.Moves.Proof.Labels
/-! # Pairs, their labels, and lists that are read by keys -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Classical Function Common
open MoulinMajority.Adaptive.Sessions (pairOf)
variable {G : Setup} {h : Option (Handle G)} {R R' : Finset (Party G)} {a b a' b' : Party G}

theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem pair_le (a b : Party G) : (pairOf a b).1 ≤ (pairOf a b).2 := min_le_max
theorem pair_cases {a b i j : Party G} (e : pairOf a b = pairOf i j) : (a, b) = (i, j) ∨ (a, b) = (j, i) := by
  simp only [pairOf, Prod.mk.injEq] at *
  rcases le_total a b with u | u <;> rcases le_total i j with v | v <;> simp_all
theorem opened_pair {F : List (Party G)} {i j : Party G} : Opened F (pairOf i j) ↔ i ∈ F ∨ j ∈ F := by
  rcases le_total i j with v | v <;> simp [Opened, pairOf, v, or_comm]
theorem pair_out (i j : Party G) (out : Bool) : pairOf (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2 = pairOf i j := by
  cases out; exacts [pair_swap .., rfl]
/-- The pair and the numbers give the direction. -/
theorem ends_eq (e : pairOf a b = pairOf a' b') (n : nums h R a b = nums h R' a' b') : a = a' ∧ b = b' := by
  refine (pair_cases e).elim (Prod.mk.inj ·) fun u => ?_
  cases u
  by_cases c : a = b
  exacts [⟨c, c.symm⟩, (nums_swap c n).elim]
/-- The labels of a run key fix those of its streams and late pads. -/
theorem rising_fixes (e : rising h R (pairOf a b) = rising h R' (pairOf a b)) : nums h R a b = nums h R' a b ∧ marks h R a b = marks h R' a b := by
  have e₀ : pairOf (pairOf a b).1 (pairOf a b).2 = pairOf a b := by unfold pairOf; simp
  have w (S : Finset (Party G)) : (if S = ∅ then 0 else 2 ^ 16 : ℕ) = 0 ∧ a ∉ S ∨ (if S = ∅ then 0 else 2 ^ 16 : ℕ) = 65536 := by split_ifs with c <;> simp [c]
  have s (S : Finset (Party G)) : Proper h S b a ↔ Proper h S a b := ⟨Proper.symm, Proper.symm⟩
  have both (p : Proper h R a b) (q : Proper h R' a b) : (a ∈ R ↔ a ∈ R') ∧ (b ∈ R ↔ b ∈ R') ∨ (a ∈ R ↔ b ∈ R) ∧ (a ∈ R' ↔ b ∈ R') := by
    obtain ⟨c, x, -⟩ | ⟨c, -, -, u, v, x, y⟩ := p <;> obtain ⟨c', x', -⟩ | ⟨c', -, -, u', v', x', y'⟩ := q
    exacts [.inr ⟨x, x'⟩, (c' c).elim, (c c').elim, by cases Option.mem_unique v v'; exact .inl ⟨x.trans x'.symm, y.trans y'.symm⟩]
  have w₁ := w R; have w₂ := w R'
  revert e
  unfold rising marks nums
  dsimp only
  generalize (if R = ∅ then 0 else 2 ^ 16 : ℕ) = u at *; generalize (if R' = ∅ then 0 else 2 ^ 16 : ℕ) = u' at *
  have key (p : Proper h R a b) (q : Proper h R' a b) (e : number R a + u = number R' a + u' ∧ number R b + u = number R' b + u' ∨
      number R a + u = number R' b + u' ∧ number R b + u = number R' a + u') :
      (number R a = number R' a ∧ number R b = number R' b) ∧ number R a + u = number R' a + u' ∧ number R b + u = number R' b + u' := by
    have := both p q
    unfold number at *
    by_cases i : a ∈ R <;> by_cases j : a ∈ R' <;> by_cases k : b ∈ R <;> by_cases l : b ∈ R' <;>
      simp only [i, j, k, l, if_true, if_false, not_true_eq_false, not_false_eq_true, and_false, false_or, and_true, true_and] at e w₁ w₂ ⊢ <;>
      first | omega | simp [i, j, k, l] at this
  obtain x | x := pair_cases e₀ <;> rw [show pairOf a b = _ from x] <;> simp only [s] <;> by_cases p : Proper h R a b <;> by_cases q : Proper h R' a b <;>
    simp only [p, q, true_and, false_and, if_true, if_false, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_self, implies_true] <;>
    split_ifs <;> simp only [Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, false_implies] <;> intro e <;> exact key p q (by omega)

section
variable {A B : Type} [BEq A] [LawfulBEq A]
theorem lookup_mem {l : List (A × B)} {a y} (e : l.lookup a = some y) : (a, y) ∈ l := by
  obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
  rw [e']; simp
theorem lookup_some {l : List (A × B)} {a y} (m : (a, y) ∈ l) : (l.lookup a).isSome := by
  cases e : l.lookup a with
  | some => rfl
  | none => exact absurd (List.lookup_eq_none_iff.1 e _ m) (by simp)
theorem lookup_more (l : List (A × B)) (a a' : A) (y : B) : (l ++ [(a, y)]).lookup a' = (l.lookup a').or (if a' = a then some y else none) := by
  rw [List.lookup_append]; congr 1; by_cases c : a' = a
  exacts [by simp [c], by simp [List.lookup_cons, c, beq_false_of_ne c]]
theorem lookup_cases (l : List (A × B)) (a a' : A) (y : B) :
    (l ++ [(a, y)]).lookup a' = l.lookup a' ∨ l.lookup a' = none ∧ a' = a ∧ (l ++ [(a, y)]).lookup a' = some y := by
  rw [lookup_more]; cases l.lookup a' <;> by_cases c : a' = a <;> simp [c]
omit [LawfulBEq A] in
theorem some_more {l l' : List (A × B)} {a} (h : (l.lookup a).isSome ∨ (l'.lookup a).isSome) : ((l ++ l').lookup a).isSome := by
  rw [List.lookup_append, Option.isSome_or]; simpa using h
end
theorem shift_law {A : Type} [AddCommGroup A] [Fintype A] (f : A) : (unif A).map (f + ·) = unif A := by
  ext y
  refine (PMF.map_apply ..).trans ((tsum_eq_single (y - f) fun x u => if_neg fun e => u ?_).trans ((if_pos (add_sub_cancel f y).symm).trans ?_))
  · rw [e, add_sub_cancel_left]
  · simp only [unif, PMF.uniformOfFintype_apply]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
