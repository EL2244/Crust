import LowerBounds.Squares.Proof.Count

/-!
# The count: an instance that meets it, and a control

The instance: `m` cells whose squares are all shown as `1`, and a nonce that reads them. It has exactly `2 ^ m`
nonces, so the count is tight.

The control drops one condition, that a mask is in no earlier entry. Two shown values `a + a' ^ 2 = 1` and
`a' + a ^ 2 = 1`, each "masked" by the other's cell, leave four nonces `a'` modulo 11 with no square shown, and
finitely many over the algebraic closure.
-/

noncomputable section

namespace LowerBounds.Squares.Witness

open MvPolynomial LowerBounds.Squares

/-- The shown squares: `x_a ^ 2 = 1` for each of the `m` cells. -/
def signsList (m : ℕ) : List (Shown ℚ (Fin m)) := (List.finRange m).map fun a => ⟨X a ^ 2, 1⟩

/-- The nonce is the list of cells. -/
def signsNonce (m : ℕ) : Fin m → MvPolynomial (Fin m) ℚ := fun i => X i

lemma signsList_triangular (m : ℕ) : Triangular ℚ (Set.univ : Set (Fin m)) (signsList m) := by
  unfold signsList
  induction List.finRange m with
  | nil => exact Triangular.nil
  | cons a l ih => exact Triangular.square a 1 ih (Set.mem_univ a)

lemma solves_signs {m : ℕ} (x : Fin m → ℚ) : Solves (signsList m) x ↔ ∀ i, x i = 1 ∨ x i = -1 := by
  simp only [Solves, signsList, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  exact forall_congr' fun i => by rw [sq]; exact mul_self_eq_one_iff

/-- Signs from `m` opened squares give exactly `2 ^ m` nonces: the count is tight. -/
theorem signs_tight (m : ℕ) :
    (nonces ℚ (signsList m) (signsNonce m)).ncard = 2 ^ m := by
  have hset : (nonces ℚ (signsList m) (signsNonce m)) =
      Set.range (fun b : Fin m → Bool => fun i => if b i then (1 : ℚ) else -1) := by
    ext p
    simp only [nonces, Set.mem_ofPred_eq, Set.mem_range, solves_signs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
      rcases hx i with h | h <;> simp [nonceAt, signsNonce, h] <;> norm_num
    · rintro ⟨b, rfl⟩
      exact ⟨fun i => if b i then (1 : ℚ) else -1, fun i => by by_cases h : b i <;> simp [h],
        funext fun i => by simp [nonceAt, signsNonce]⟩
  have hinj : Function.Injective (fun b : Fin m → Bool => fun i => if b i then (1 : ℚ) else -1) := by
    intro b b' h
    funext i
    have := congrFun h i
    cases h1 : b i <;> cases h2 : b' i <;> simp only [h1, h2] at this <;> first | rfl | norm_num at this
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The instance meets every hypothesis of the count, with `|R| = m`. -/
theorem signs_meets (m : ℕ) :
    Triangular ℚ ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (signsList m) ∧
    (∀ a ∈ (Finset.univ : Finset (Fin m)), ∃ v : ℚ, (⟨X a ^ 2, v⟩ : Shown ℚ (Fin m)) ∈ signsList m) ∧
    (nonces ℚ (signsList m) (signsNonce m)).Finite := by
  refine ⟨by simpa using signsList_triangular m, fun a _ => ⟨1, by simp [signsList]⟩, ?_⟩
  apply (Set.finite_range (fun b : Fin m → Bool => fun i => if b i then (1 : ℚ) else -1)).subset
  rintro _ ⟨x, hx, rfl⟩
  rw [solves_signs] at hx
  refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
  rcases hx i with h | h <;> simp [nonceAt, signsNonce, h] <;> norm_num

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- `Triangular` without the condition that a mask is in no earlier entry. -/
inductive TriangularStaleMask (K : Type*) [Field K] {F Cell : Type*} [Field F] [Algebra F K] (R : Set Cell) :
    List (Shown F Cell) → Prop
  | nil : TriangularStaleMask K R []
  | square {L : List (Shown F Cell)} (a : Cell) (v : F) :
      TriangularStaleMask K R L → a ∈ R → TriangularStaleMask K R (⟨X a ^ 2, v⟩ :: L)
  | masked {L : List (Shown F Cell)} (u : Cell) (c : F) (g : MvPolynomial Cell F) (v : F) :
      TriangularStaleMask K R L → c ≠ 0 → u ∉ R → u ∉ g.vars →
      TriangularStaleMask K R (⟨MvPolynomial.C c * X u + g, v⟩ :: L)

/-- The two crossed entries: `a' + a ^ 2 = 1`, shown after `a + a' ^ 2 = 1`, with `a = 0` and `a' = 1`. -/
def crossed : List (Shown (ZMod 11) (Fin 2)) :=
  [⟨MvPolynomial.C 1 * X 1 + X 0 ^ 2, 1⟩, ⟨MvPolynomial.C 1 * X 0 + X 1 ^ 2, 1⟩]

/-- The nonce is the cell `a'`. -/
def crossedNonce : Fin 1 → MvPolynomial (Fin 2) (ZMod 11) := fun _ => X 1

/-- The algebraic closure of the field with 11 elements. -/
abbrev Kc := AlgebraicClosure (ZMod 11)

lemma crossed_loose : TriangularStaleMask Kc (∅ : Set (Fin 2)) crossed := by
  have h0 : ∀ i j : Fin 2, i ≠ j → i ∉ ((X j ^ 2 : MvPolynomial (Fin 2) (ZMod 11))).vars := by
    intro i j hij hi
    have := vars_pow (X j : MvPolynomial (Fin 2) (ZMod 11)) 2 hi
    rw [vars_X, Finset.mem_singleton] at this
    exact hij this
  exact TriangularStaleMask.masked 1 1 _ 1
    (TriangularStaleMask.masked 0 1 _ 1 TriangularStaleMask.nil one_ne_zero (by simp) (h0 0 1 (by decide)))
    one_ne_zero (by simp) (h0 1 0 (by decide))

lemma crossed_solves {K : Type*} [Field K] [Algebra (ZMod 11) K] (x : Fin 2 → K) :
    Solves crossed x ↔ x 1 + x 0 ^ 2 = 1 ∧ x 0 + x 1 ^ 2 = 1 := by
  simp [Solves, crossed]

lemma crossed_finite :
    (nonces Kc crossed crossedNonce).Finite := by
  classical
  let P : Polynomial Kc := Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + Polynomial.X
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (fun q => Polynomial.coeff q 4) h
    simp [P, Polynomial.coeff_X, Polynomial.coeff_X_pow] at this
  apply ((P.roots.toFinset : Set Kc).toFinite.image fun r => fun _ : Fin 1 => r).subset
  rintro _ ⟨x, hx, rfl⟩
  rw [crossed_solves] at hx
  refine ⟨x 1, ?_, funext fun _ => by simp [nonceAt, crossedNonce]⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot,
    P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  have h0 : x 0 = 1 - x 1 ^ 2 := by linear_combination hx.2
  have h1 := hx.1
  rw [h0] at h1
  linear_combination h1

/-- Four nonces modulo 11 with no square shown. -/
lemma crossed_four :
    4 ≤ (nonces (ZMod 11) crossed crossedNonce).ncard := by
  let S : Finset (Fin 1 → ZMod 11) := {![0], ![1], ![3], ![7]}
  have hS : S.card = 4 := by decide
  rw [← hS, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro p hp
  simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨![1, 0], by rw [crossed_solves]; decide, funext fun i => by fin_cases i; simp [nonceAt, crossedNonce]⟩
  · exact ⟨![0, 1], by rw [crossed_solves]; decide, funext fun i => by fin_cases i; simp [nonceAt, crossedNonce]⟩
  · exact ⟨![3, 3], by rw [crossed_solves]; decide, funext fun i => by fin_cases i; simp [nonceAt, crossedNonce]⟩
  · exact ⟨![7, 7], by rw [crossed_solves]; decide, funext fun i => by fin_cases i; simp [nonceAt, crossedNonce]⟩

/-- **Control.** With stale masks allowed, the count fails: no root, finitely many nonces over the algebraic closure,
and four nonces modulo 11, above `2 ^ 0`. -/
theorem control_stale_mask :
    TriangularStaleMask Kc (∅ : Set (Fin 2)) crossed ∧
    (nonces Kc crossed crossedNonce).Finite ∧
    2 ^ (∅ : Finset (Fin 2)).card <
      (nonces (ZMod 11) crossed crossedNonce).ncard :=
  ⟨crossed_loose, crossed_finite, by simpa using lt_of_lt_of_le (by norm_num) crossed_four⟩

end LowerBounds.Squares.Witness

end
