import Glaze.Menu.Proof.Lane

/-! # A lane on wires at the numbers of proofs/glaze-menu.md, and controls

A coin on a chain of 18 in four rounds, with the comb of 64, has 24 sources, 15 masks, one plain slot and 40 opened values. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Menu.Witness

open Matrix Finset
open Glaze.Lasting (root chance seven_no_square)
open scoped Classical
open Moulin (P Fp)

section Tools
variable {p n : ℕ} [Fact p.Prime]

/-- A sum of `n` squares of forms in `n` slots has a square determinant. -/
theorem det_square (hp : p ≠ 2) {A : Quad p n} (hA : A.IsSymm) (f : Fin n → Form p n)
    (h : ∀ a, ∑ i, (f i ⬝ᵥ a) ^ 2 = a ⬝ᵥ A *ᵥ a) : IsSquare A.det := by
  have e : A - (of f)ᵀ * of f = 0 := eq_zero_of_tries hp (hA.sub (isSymm_transpose_mul_self _)) fun v _ => by
    rw [sub_mulVec, dotProduct_sub, ← h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_eq_zero]
    exact sum_congr rfl fun i _ => sq _
  exact ⟨(of f).det, by rw [sub_eq_zero.1 e, det_mul, det_transpose]⟩

theorem pivot_unit {A : Quad p n} {v : Form p n} {i : Fin n} (hi : A i i ≠ 0) (h : pivot A = some v) :
    ∃ j, v = Pi.single j 1 := by
  rw [pivot, tries, List.find?_append] at h
  cases h' : ((List.finRange n).map fun i => (Pi.single i 1 : Form p n)).find? fun v => v ⬝ᵥ A *ᵥ v ≠ 0 with
  | none =>
    have := List.find?_eq_none.1 h' _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
    rw [single_quad] at this
    exact absurd (by simpa using hi) this
  | some w =>
    rw [h', Option.some_or, Option.some.injEq] at h
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h')
    exact ⟨j, h ▸ hj.symm⟩

theorem lower_diagonal (w : Form p n) (i : Fin n) (hi : w i ≠ 0) :
    lower (diagonal w) (Pi.single i 1) = diagonal (Function.update w i 0) := by
  ext a b
  rw [lower, single_quad, diagonal_apply_eq]
  by_cases ha : a = i
  · by_cases hb : b = i
    · simp [vecMulVec_apply, ha, hb, hi]
    · simp [vecMulVec_apply, ha, hb, Ne.symm hb]
  · simp [vecMulVec_apply, diagonal_apply, ha]

/-- On a diagonal matrix with entries 0 and `c`, each factor is `1/c`. -/
theorem factors_diagonal (c : ZMod p) (k : ℕ) : ∀ w : Form p n, (∀ i, w i = 0 ∨ w i = c) →
    ∀ x ∈ steps k (diagonal w), x.1 = c⁻¹ := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    intro w hw x hx
    cases h : pivot (diagonal w) with
    | none => simp [steps_none h] at hx
    | some v =>
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra h0
        rw [show w = 0 from funext fun i => not_not.1 fun e => h0 ⟨i, e⟩] at h
        exact absurd (pivot_zero.symm.trans (by simpa using h)) (Option.some_ne_none v).symm
      obtain ⟨j, rfl⟩ := pivot_unit (i := i) (by simpa using hi) h
      have hj := pivot_ne h
      rw [single_quad, diagonal_apply_eq] at hj
      rw [steps_some h, List.mem_cons, single_quad, diagonal_apply_eq, lower_diagonal w j hj] at hx
      rcases hx with rfl | hx
      · rw [(hw j).resolve_left hj]
      · refine ih _ (fun i => ?_) x hx
        rw [Function.update_apply]
        split_ifs
        · exact .inl rfl
        · exact hw i

theorem turn_zero (ν : ZMod p) : ∀ l : List (Form p n), (∀ f ∈ l, f = 0) →
    (∀ f ∈ (turn ν l).1, f = 0) ∧ (turn ν l).2 = 0
  | [], _ => by simp [turn]
  | [x], h => by simp [turn, h x (by simp)]
  | x :: y :: l, h => by
    have := turn_zero ν l fun f hf => h f (by simp [hf])
    simpa [turn, h x (by simp), h y (by simp)] using this

theorem sum_zero_of_odd (ν : ZMod p) {A : Quad p n} (hp : plain A = []) (ho : ∀ f ∈ (odd ν A).reverse, f = 0)
    (a : Form p n) : ∑ s, weight ν s * (form ν A s ⬝ᵥ a) ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := turn_zero ν _ ho
  have hf : ∀ s, form ν A s = 0
    | none => h2
    | some i => by
      rw [form, ones, hp, List.nil_append, List.getD_eq_getElem?_getD]
      cases h : (turn ν (odd ν A).reverse).1[(i : ℕ)]? with
      | none => rfl
      | some f => exact h1 f (List.mem_of_getElem? h)
  simp [hf]

theorem root_eq_zero {x : ZMod p} (h : ¬ IsSquare x ∨ x = 0) : root x = 0 := by
  unfold root
  split_ifs with h'
  · rcases h with h | h
    · exact absurd ⟨_, h'.choose_spec.1.symm.trans (sq _)⟩ h
    · exact pow_eq_zero_iff two_ne_zero |>.1 (h'.choose_spec.1.trans h)
  · rfl

theorem chance_one {α : Type} [Fintype α] [Nonempty α] {E : α → Prop} (h : ∀ a, E a) : chance E = 1 := by
  unfold chance
  rw [filter_true_of_mem fun a _ => h a, card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)]

end Tools

theorem P_ne_two : P ≠ 2 := ne_two_of_not_isSquare seven_no_square

theorem seven_inv : ¬ IsSquare (7 : Fp)⁻¹ := by simpa using seven_no_square

/-- Seven times the identity on 39 slots. -/
def sevens : Quad P 39 := diagonal fun _ => 7

theorem sevens_factor : ∀ x ∈ steps 39 sevens, x.1 = 7⁻¹ := factors_diagonal 7 39 _ fun _ => .inr rfl

theorem sevens_rank : sevens.rank = 39 := by
  have : (7 : Fp) ≠ 0 := Lasting.ne_zero_of_not_isSquare seven_no_square
  simp [sevens, rank_diagonal, this]

/-- The premises hold at the prime `P` with `ν = 7`, and there `α = 1`. -/
theorem lane_premises : P = 240 * 2 ^ 13 * 8380417 + 1 ∧ P.Prime ∧ P ≠ 2 ∧ ¬ IsSquare (7 : Fp) ∧ alpha (7 : Fp) = 1 := by
  refine ⟨by norm_num, Moulin.prime_P, P_ne_two, seven_no_square, le_antisymm (Nat.sInf_le ⟨one_pos, ?_⟩)
    (alpha_mem seven_no_square).1⟩
  rw [show (7 : Fp) - ((1 : ℕ) : Fp) ^ 2 = 6 by norm_num, ZMod.euler_criterion _ (by decide)]
  show (6 : ZMod 16476570255361) ^ 8238285127680 = 1
  reduce_mod_char

/-- On 39 slots the identity gives 39 forms, all of factor 1. -/
theorem all_plain : (steps 39 (1 : Quad P 39)).length = 39 ∧ (plain (1 : Quad P 39)).length = 39 := by
  have h : (steps 39 (1 : Quad P 39)).length = 39 := by rw [steps_length P_ne_two isSymm_one]; simp
  have h1 : ∀ x ∈ steps 39 (1 : Quad P 39), x.1 = 1⁻¹ := factors_diagonal 1 39 _ fun _ => .inr rfl
  refine ⟨h, ?_⟩
  rw [plain, List.length_map, List.filter_eq_self.2 fun x hx => by simp [h1 x hx], h]

/-- Seven times the identity on 39 slots gives 39 forms of factor 7. Of these 38 are turned, and the slot of weight 7 takes
a form that is not zero. -/
theorem all_odd : (odd 7 sevens).length = 39 ∧ (plain sevens).length = 0 ∧ (ones 7 sevens).length = 38 ∧
    form 7 sevens none ≠ 0 := by
  have hs : sevens.IsSymm := isSymm_diagonal _
  have h : (odd 7 sevens).length = 39 := by
    rw [odd, List.length_map, List.filter_eq_self.2 fun x hx => by simpa [sevens_factor x hx] using seven_no_square,
      steps_length P_ne_two hs, sevens_rank]
  have h1 := ones_length seven_no_square hs
  have h2 := plain_add_odd (ν := (7 : Fp)) sevens
  rw [steps_length P_ne_two hs] at h2
  rw [sevens_rank] at h1 h2
  refine ⟨h, by omega, by omega, fun h0 => seven_no_square ?_⟩
  obtain ⟨r, hr⟩ := det_square P_ne_two hs (fun i => form 7 sevens (some i)) fun a => by
    have := slots_sum seven_no_square hs a
    rw [Fintype.sum_option, h0] at this
    simpa [weight] using this
  have h7 : (7 : Fp) ≠ 0 := Lasting.ne_zero_of_not_isSquare seven_no_square
  rw [sevens, det_diagonal, prod_const, card_univ, Fintype.card_fin] at hr
  refine ⟨r / 7 ^ 19, ?_⟩
  field_simp
  linear_combination hr

/-- A coin on 39 slots with one opening, the product of the first two slots. -/
def product : Wired P 39 1 1 where
  quad _ := Matrix.single 0 1 1
  lin _ := 0
  plain _ := 0
  const _ := 0

theorem product_matrix (i j : Fin 39) :
    product.matrix 1 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2⁻¹ else 0 := by
  simp only [Wired.matrix, product, Matrix.smul_apply, Matrix.add_apply, transpose_apply, Matrix.single_apply,
    univ_unique, sum_singleton, Pi.one_apply, smul_eq_mul, one_mul]
  by_cases h1 : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · by_cases h2 : i = 1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h2
      simp
    · rw [if_neg fun h => h1 ⟨h.1.symm, h.2.symm⟩, if_neg fun h => h2 ⟨h.2.symm, h.1.symm⟩, if_neg (not_or.2 ⟨h1, h2⟩)]
      simp

theorem product_diagonal (i : Fin 39) : product.matrix 1 i i = 0 := by
  rw [product_matrix, if_neg]
  omega

theorem product_ne : product.matrix 1 ≠ 0 := fun h => by
  have := product_matrix 0 1
  rw [h] at this
  exact inv_ne_zero (two_ne_zero_of_ne P_ne_two) (by simpa using this.symm)

/-- On the opening of a product of two slots, the rule takes the sum of their two unit vectors. -/
theorem sum_of_two : (∀ a b, product.truth a b 0 = a 0 * a 1) ∧
    pivot (product.matrix 1) = some (Pi.single 0 1 + Pi.single 1 1) := by
  refine ⟨fun a b => ?_, ?_⟩
  · have : Matrix.single (0 : Fin 39) (1 : Fin 39) (1 : Fp) *ᵥ a = Pi.single 0 (1 * a 1) := single_mulVec ..
    simp [Wired.truth, Wired.rest, product, this]
  cases h : pivot (product.matrix 1) with
  | none => exact absurd ((pivot_none_iff P_ne_two (product.matrix_symm 1)).1 h) product_ne
  | some v =>
    have hv := pivot_ne h
    rcases List.mem_append.1 (List.mem_of_find?_eq_some h) with hm | hm
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
      rw [single_quad] at hv
      exact absurd (product_diagonal i) hv
    · obtain ⟨i, -, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
      have hij : i < j := by simpa using (List.mem_filter.1 hj).2
      rw [pair_quad, product_diagonal, product_diagonal, product_matrix, product_matrix] at hv
      by_cases e : i = 0 ∧ j = 1
      · rw [e.1, e.2]
      · rw [if_neg (by omega), if_neg (by omega)] at hv
        simp at hv

/-- Control: on the same opening no unit vector serves, though the matrix is not zero. -/
theorem units_fail : product.matrix 1 ≠ 0 ∧
    ∀ i, (Pi.single i 1 : Form P 39) ⬝ᵥ product.matrix 1 *ᵥ (Pi.single i 1 : Form P 39) = 0 :=
  ⟨product_ne, fun i => by rw [single_quad, product_diagonal]⟩

/-- Control: with no slot of weight 7, no 39 forms give the quadratic form with the diagonal 7, 1, .., 1. -/
theorem seven_needed : ¬ ∃ f : Fin 39 → Form P 39, ∀ a,
    ∑ i, (f i ⬝ᵥ a) ^ 2 = a ⬝ᵥ (diagonal fun i => if i = 0 then 7 else 1 : Quad P 39) *ᵥ a := by
  rintro ⟨f, h⟩
  have := det_square P_ne_two (isSymm_diagonal _) f h
  rw [det_diagonal, prod_ite_eq' univ (0 : Fin 39) fun _ => (7 : Fp), if_pos (mem_univ _)] at this
  exact seven_no_square this

/-- Control: if `ν` is a square, the weighted squares of the forms miss seven times the identity. -/
theorem square_fails (ν : Fp) (hν : IsSquare ν) :
    ∃ a, ∑ s, weight ν s * (form ν sevens s ⬝ᵥ a) ^ 2 ≠ a ⬝ᵥ sevens *ᵥ a := by
  have hp : plain sevens = [] := by
    rw [plain, List.filter_eq_nil_iff.2 fun x hx => by simpa [sevens_factor x hx] using seven_no_square, List.map_nil]
  have ho : ∀ f ∈ (odd ν sevens).reverse, f = 0 := fun f hf => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hf)
    rw [sevens_factor x (List.mem_filter.1 hx).1, root_eq_zero, zero_smul]
    by_cases h0 : ν = 0
    · exact .inr (by rw [h0, div_zero])
    · exact .inl fun h => seven_inv (by simpa [h0] using h.mul hν)
  refine ⟨Pi.single 0 1, ?_⟩
  rw [sum_zero_of_odd ν hp ho, single_quad]
  exact (Lasting.ne_zero_of_not_isSquare seven_no_square).symm

/-- Control: modulo 2 the rule finds no vector on a symmetric matrix that is not zero. -/
theorem two_fails : ∃ A : Quad 2 2, A.IsSymm ∧ A ≠ 0 ∧ pivot A = none := by
  refine ⟨!![0, 1; 1, 0], by decide, by decide, List.find?_eq_none.2 fun v _ => ?_⟩
  have : ∀ v : Fin 2 → ZMod 2, v ⬝ᵥ !![0, 1; 1, 0] *ᵥ v = 0 := by decide
  simpa using this v

/-- Control: on a matrix that is not symmetric a step misses the identity of quadratic forms. -/
theorem rule_symmetry_needed : ∃ (A : Quad P 2) (v a : Form P 2), pivot A = some v ∧
    a ⬝ᵥ A *ᵥ a ≠ (v ⬝ᵥ A *ᵥ v)⁻¹ * (A *ᵥ v ⬝ᵥ a) ^ 2 + a ⬝ᵥ lower A v *ᵥ a := by
  refine ⟨!![1, 1; 0, 0], Pi.single 0 1, ![1, 1], ?_, ?_⟩
  · rw [pivot, tries, List.finRange_succ, List.map_cons, List.cons_append, List.find?_cons_of_pos]
    rw [single_quad]
    simp
  · rw [lower, single_quad]
    simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Control: errors on 40 openings that follow the weights are never zero, and their weighted sum is always zero. -/
theorem late_errors : ∃ e : Form P 40 → Form P 40, (∀ ψ, e ψ ≠ 0) ∧ chance (fun ψ => ∑ j, ψ j * e ψ j = 0) = 1 := by
  refine ⟨fun ψ => if ψ 0 = 0 then Pi.single 0 1 else Pi.single 0 (ψ 1) - Pi.single 1 (ψ 0), fun ψ h => ?_, ?_⟩
  · by_cases h0 : ψ 0 = 0
    · simpa [h0] using congrFun h 0
    · simpa [h0] using congrFun h 1
  · refine chance_one fun ψ => ?_
    show ψ ⬝ᵥ _ = 0
    beta_reduce
    split_ifs with h0
    · simp [h0]
    · simp [mul_comm]

/-- Control: errors that are all zero meet zero under all weights. -/
theorem zero_errors : chance (fun ψ : Form P 40 => ∑ j, ψ j * (0 : Form P 40) j = 0) = 1 :=
  chance_one fun ψ => by simp

/-- Control: on each coin with 39 slots and 40 openings and under all weights, one false difference moves the gap of the
lane's equation off the weighted sum of the errors, with all openings true. -/
theorem false_difference (κ : Wired P 39 1 40) (ψ : Form P 40) :
    ∃ (a : Form P 39) (b : Form P 1) (sp df : Option (Fin 39) → Fp) (u ss : Fp),
      (∀ s, s ≠ none → df s = form 7 (κ.matrix ψ) s ⬝ᵥ a - sp s) ∧
      (κ.Lf ψ (κ.truth a b) a b - 2 * ∑ s, weight 7 s * df s * sp s - u) - (∑ s, weight 7 s * df s ^ 2 + ss) ≠
        ∑ j, ψ j * (κ.truth a b j - κ.truth a b j) - (ss - (∑ s, weight 7 s * sp s ^ 2 - u)) := by
  refine ⟨0, 0, 0, Pi.single none 1, 0, 0, fun s hs => by simp [Pi.single_eq_of_ne hs], ?_⟩
  have : (7 : Fp) ≠ 0 := Lasting.ne_zero_of_not_isSquare seven_no_square
  simpa [Wired.Lf, Wired.truth, Fintype.sum_option, weight] using this

/-- Control: if the spare sum may follow the weights, each list of opened values meets the equation of a lane. -/
theorem late_sum (κ : Wired P 39 1 40) (t ψ : Form P 40) (a : Form P 39) (b : Form P 1) (sp : Option (Fin 39) → Fp) (u : Fp) :
    ∃ ss, κ.Lf ψ t a b - 2 * ∑ s, weight 7 s * (form 7 (κ.matrix ψ) s ⬝ᵥ a - sp s) * sp s - u =
      ∑ s, weight 7 s * (form 7 (κ.matrix ψ) s ⬝ᵥ a - sp s) ^ 2 + ss :=
  ⟨_, (add_sub_cancel _ _).symm⟩

end Glaze.Menu.Witness

end
