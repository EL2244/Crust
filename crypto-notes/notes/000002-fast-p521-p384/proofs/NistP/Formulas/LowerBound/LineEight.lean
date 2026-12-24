import NistP.Formulas.LowerBound.PlaneSeven

/-!
# The line model in four and four multiplications

`eight_le_line` says that each of two rounds needs four multiplications in the line model. Four and four suffice over every field in which
2 is not zero. The results `N₄, f L, f Z` are quadrics in the four products of round 1. Their eight common zeros lie over three
places of the plane: four where the curve has a cusp, two where it has a node, two at `λ = ∞`. The quadrics that vanish twice at
each place form a space of dimension four, and four products of two planes span it. In characteristic 3 the node meets the cusp, and a program found by search serves.
-/
namespace NistP.LowerBound.FourSquares

open MvPolynomial

variable {K : Type*} [Field K]

theorem mem_of_intCast_mul_mem {V : Submodule K (B K)} (c : ℤ) (hc : (c : K) ≠ 0) {x : B K} (h : (c : B K) * x ∈ V) :
    x ∈ V := by
  have e : (c : B K) * x = (c : K) • x := by rw [Algebra.smul_def, map_intCast]
  rw [e] at h
  exact (V.smul_mem_iff hc).1 h

theorem line_eight_of_three_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ (p : Fin 4 → B K) (q : Fin 4 → B K) (V : Submodule K (B K)), TwoRounds p q V ∧ DoublesLine V := by
  have x := fun i : Fin 4 => X_mem_inputs (K := K) i
  have hY : X 0 + ((2 : ℤ) : B K) * X 2 ∈ inputs K (Fin 4) := add_mem (x 0) (intCast_mul_mem 2 (x 2))
  have hM : X 1 - ((4 : ℤ) : B K) * X 0 ∈ inputs K (Fin 4) := sub_mem (x 1) (intCast_mul_mem 4 (x 0))
  let p : Fin 4 → B K := ![X 0 * X 0, X 2 * (X 0 + ((2 : ℤ) : B K) * X 2), X 1 * (X 0 + ((2 : ℤ) : B K) * X 2),
    X 2 * (X 1 - ((4 : ℤ) : B K) * X 0)]
  have hp : ∀ i, p i ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have m := fun (c : ℤ) (i : Fin 4) => intCast_mul_mem c (hp i)
  let q : Fin 4 → B K := ![(p 0 + (3 : ℤ) * p 3) * (p 0 + (3 : ℤ) * p 3),
    ((3 : ℤ) * p 0 + (2 : ℤ) * p 2) * ((3 : ℤ) * p 1 - p 0 - p 3),
    p 0 * ((9 : ℤ) * p 1 - p 0 + (3 : ℤ) * p 3),
    ((9 : ℤ) * p 3 - (3 : ℤ) * p 0 - (4 : ℤ) * p 2) * (p 0 + p 3)]
  have hq : ∀ j, q j ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q) :=
    fun j => Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  have n := fun (c : ℤ) (j : Fin 4) => intCast_mul_mem c (hq j)
  have c9 : ((9 : ℤ) : K) ≠ 0 := by
    rw [show ((9 : ℤ) : K) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3
  have c36 : ((36 : ℤ) : K) ≠ 0 := by
    rw [show ((36 : ℤ) : K) = (2 * 3) ^ 2 by norm_num]; exact pow_ne_zero _ (mul_ne_zero h2 h3)
  have c48 : ((48 : ℤ) : K) ≠ 0 := by
    rw [show ((48 : ℤ) : K) = 2 ^ 4 * 3 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  refine ⟨p, q, _, ⟨fun i => ?_, fun j => ?_, rfl⟩, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [⟨_, x 0, _, x 0, rfl⟩, ⟨_, x 2, _, hY, rfl⟩, ⟨_, x 1, _, hY, rfl⟩, ⟨_, x 2, _, hM, rfl⟩]
  · fin_cases j
    exacts [⟨_, add_mem (hp 0) (m 3 3), _, add_mem (hp 0) (m 3 3), rfl⟩,
      ⟨_, add_mem (m 3 0) (m 2 2), _, sub_mem (sub_mem (m 3 1) (hp 0)) (hp 3), rfl⟩,
      ⟨_, hp 0, _, add_mem (sub_mem (m 9 1) (hp 0)) (m 3 3), rfl⟩,
      ⟨_, sub_mem (sub_mem (m 9 3) (m 3 0)) (m 4 2), _, add_mem (hp 0) (hp 3), rfl⟩]
  · refine mem_of_intCast_mul_mem 9 c9 ?_
    convert sub_mem (hq 0) (n 8 2) using 1
    simp only [q, p, lineN, Matrix.cons_val]; push_cast; ring
  · refine mem_of_intCast_mul_mem 36 c36 ?_
    convert sub_mem (add_mem (n 5 0) (n 32 2)) (n 9 3) using 1
    simp only [q, p, lineF, Matrix.cons_val]; push_cast; ring
  · refine mem_of_intCast_mul_mem 48 c48 ?_
    convert sub_mem (sub_mem (add_mem (hq 0) (n 2 1)) (n 2 2)) (hq 3) using 1
    simp only [q, p, lineF, Matrix.cons_val]; push_cast; ring

theorem line_eight_of_three_eq_zero (h3 : (3 : K) = 0) :
    ∃ (p : Fin 4 → B K) (q : Fin 4 → B K) (V : Submodule K (B K)), TwoRounds p q V ∧ DoublesLine V := by
  have x := fun i : Fin 4 => X_mem_inputs (K := K) i
  have t : (3 : B K) = 0 := by rw [← map_ofNat (C : K →+* B K) 3, h3, map_zero]
  let p : Fin 4 → B K := ![X 0 * X 2, X 2 * X 2, X 1 * (X 0 + X 2), (X 0 + X 2 + X 2) * (X 0 + X 1)]
  have hp : ∀ i, p i ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hs := sub_mem (sub_mem (sub_mem (hp 3) (hp 2)) (hp 0)) (hp 0)
  let q : Fin 4 → B K := ![p 0 * p 0, (p 0 + p 1) * (p 3 - p 2 - p 0 - p 0),
    (p 3 - p 2 - p 0 - p 0 - p 1) * (p 3 - p 2 - p 0 - p 0 - p 2),
    (p 3 - p 2 - p 0 - p 0 + p 0) * (p 3 - p 2 - p 0 - p 0 + p 2 - p 0)]
  have hq : ∀ j, q j ∈ inputs K (Fin 4) ⊔ Submodule.span K (Set.range p) ⊔ Submodule.span K (Set.range q) :=
    fun j => Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨p, q, _, ⟨fun i => ?_, fun j => ?_, rfl⟩, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [⟨_, x 0, _, x 2, rfl⟩, ⟨_, x 2, _, x 2, rfl⟩, ⟨_, x 1, _, add_mem (x 0) (x 2), rfl⟩,
      ⟨_, add_mem (add_mem (x 0) (x 2)) (x 2), _, add_mem (x 0) (x 1), rfl⟩]
  · fin_cases j
    exacts [⟨_, hp 0, _, hp 0, rfl⟩, ⟨_, add_mem (hp 0) (hp 1), _, hs, rfl⟩,
      ⟨_, sub_mem hs (hp 1), _, sub_mem hs (hp 2), rfl⟩,
      ⟨_, add_mem hs (hp 0), _, sub_mem (add_mem hs (hp 2)) (hp 0), rfl⟩]
  · convert sub_mem (sub_mem (hq 0) (hq 2)) (hq 3) using 1
    simp only [q, p, lineN, Matrix.cons_val]
    linear_combination (X 1 ^ 2 * X 2 ^ 2 + X 1 * X 0 ^ 2 * X 2 - 2 * X 1 * X 0 * X 2 ^ 2 + X 0 ^ 4 - X 0 ^ 2 * X 2 ^ 2) * t
  · convert sub_mem (hq 2) (hq 3) using 1
    simp only [q, p, lineF, Matrix.cons_val]
    linear_combination (X 1 ^ 2 * X 0 * X 2 + X 1 ^ 2 * X 2 ^ 2 + X 1 * X 0 ^ 3 + X 1 * X 0 ^ 2 * X 2) * t
  · convert sub_mem (hq 1) (hq 0) using 1
    simp only [q, p, lineF, Matrix.cons_val]; ring

/-- STATUS: Over any field of characteristic not 2, two rounds of four and four multiplications give the results `N₄, f L, f Z` of the
line model. With `eight_le_line`, eight multiplications are the least for two rounds. -/
theorem line_eight (h2 : (2 : K) ≠ 0) :
    ∃ (p : Fin 4 → B K) (q : Fin 4 → B K) (V : Submodule K (B K)), TwoRounds p q V ∧ DoublesLine V := by
  by_cases h3 : (3 : K) = 0
  exacts [line_eight_of_three_eq_zero h3, line_eight_of_three_ne_zero h2 h3]

end NistP.LowerBound.FourSquares
