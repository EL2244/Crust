import Glaze.Menu.Statement.Lane

/-! # The rule of a lane lowers the rank -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Menu

open Matrix Module
open scoped Classical

variable {p n : ℕ} [Fact p.Prime]

theorem single_mem_tries (i : Fin n) : (Pi.single i 1 : Form p n) ∈ tries p n :=
  List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)

theorem pair_mem_tries {i j : Fin n} (h : i < j) : (Pi.single i 1 + Pi.single j 1 : Form p n) ∈ tries p n :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simpa using h⟩, rfl⟩⟩)

theorem single_quad (A : Quad p n) (i j : Fin n) :
    (Pi.single i 1 : Form p n) ⬝ᵥ A *ᵥ (Pi.single j 1 : Form p n) = A i j := by
  simp

theorem pair_quad (A : Quad p n) (i j : Fin n) :
    (Pi.single i 1 + Pi.single j 1 : Form p n) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1 : Form p n) =
      A i i + A i j + A j i + A j j := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, single_quad, single_quad, single_quad, single_quad]
  ring

theorem two_ne_zero_of_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : (p : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

/-- A symmetric matrix whose form vanishes at unit vectors and at sums of two is zero. -/
theorem eq_zero_of_tries (hp : p ≠ 2) {A : Quad p n} (hA : A.IsSymm) (h : ∀ v ∈ tries p n, v ⬝ᵥ A *ᵥ v = 0) : A = 0 := by
  have hd : ∀ i, A i i = 0 := fun i => by rw [← single_quad A i i]; exact h _ (single_mem_tries i)
  have hl : ∀ i j, i < j → A i j = 0 := fun i j hij => by
    have := h _ (pair_mem_tries hij)
    rw [pair_quad, hd, hd, hA.apply i j] at this
    exact (mul_eq_zero.1 (show 2 * A i j = 0 by linear_combination this)).resolve_left (two_ne_zero_of_ne hp)
  ext i j
  rcases lt_trichotomy i j with h1 | rfl | h1
  · exact hl i j h1
  · exact hd i
  · rw [← hA.apply i j]; exact hl j i h1

theorem pivot_zero : pivot (0 : Quad p n) = none := by simp [pivot]

theorem pivot_none_iff (hp : p ≠ 2) {A : Quad p n} (hA : A.IsSymm) : pivot A = none ↔ A = 0 :=
  ⟨fun h => eq_zero_of_tries hp hA fun v hv => by simpa using List.find?_eq_none.1 h v hv, fun h => h ▸ pivot_zero⟩

theorem pivot_ne {A : Quad p n} {v : Form p n} (h : pivot A = some v) : v ⬝ᵥ A *ᵥ v ≠ 0 := by
  simpa using List.find?_some h

theorem vecMul_symm {A : Quad p n} (hA : A.IsSymm) (v : Form p n) : v ᵥ* A = A *ᵥ v := by
  rw [← vecMul_transpose, hA.eq]

theorem lower_mulVec {A : Quad p n} (hA : A.IsSymm) (v x : Form p n) :
    lower A v *ᵥ x = A *ᵥ x - ((v ⬝ᵥ A *ᵥ v)⁻¹ * (A *ᵥ v ⬝ᵥ x)) • A *ᵥ v := by
  rw [lower, vecMul_symm hA, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

theorem lower_symm {A : Quad p n} (hA : A.IsSymm) (v : Form p n) : (lower A v).IsSymm := by
  rw [lower, vecMul_symm hA, IsSymm, transpose_sub, transpose_smul, transpose_vecMulVec, hA.eq]

theorem dot_symm {A : Quad p n} (hA : A.IsSymm) (v x : Form p n) : A *ᵥ v ⬝ᵥ x = v ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, vecMul_symm hA]

theorem lower_quad {A : Quad p n} (hA : A.IsSymm) (v a : Form p n) :
    a ⬝ᵥ A *ᵥ a = (v ⬝ᵥ A *ᵥ v)⁻¹ * (A *ᵥ v ⬝ᵥ a) ^ 2 + a ⬝ᵥ lower A v *ᵥ a := by
  rw [lower_mulVec hA, dotProduct_sub, dotProduct_smul, dotProduct_comm a (A *ᵥ v), smul_eq_mul]
  ring

theorem lower_rank {A : Quad p n} (hA : A.IsSymm) {v : Form p n} (hv : v ⬝ᵥ A *ᵥ v ≠ 0) :
    (lower A v).rank + 1 = A.rank := by
  have hw : A *ᵥ v ≠ 0 := fun h => hv (by rw [h, dotProduct_zero])
  have hker : LinearMap.ker A.mulVecLin < LinearMap.ker (lower A v).mulVecLin := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun h => hw ?_
    · have hx' : A *ᵥ x = 0 := hx
      show lower A v *ᵥ x = 0
      rw [lower_mulVec hA, dot_symm hA, hx']
      simp
    · have : v ∈ LinearMap.ker (lower A v).mulVecLin := by
        show lower A v *ᵥ v = 0
        rw [lower_mulVec hA, dot_symm hA, inv_mul_cancel₀ hv, one_smul, sub_self]
      rw [← h] at this
      exact this
  have h1 := Submodule.finrank_lt_finrank_of_lt hker
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker (lower A v).mulVecLin
  have hr : LinearMap.range A.mulVecLin ≤ LinearMap.range (lower A v).mulVecLin ⊔ Submodule.span (ZMod p) {A *ᵥ v} := by
    rintro _ ⟨x, rfl⟩
    have : A.mulVecLin x = lower A v *ᵥ x + ((v ⬝ᵥ A *ᵥ v)⁻¹ * (A *ᵥ v ⬝ᵥ x)) • A *ᵥ v := by
      rw [lower_mulVec hA, sub_add_cancel]; rfl
    rw [this]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h4 := (Submodule.finrank_mono hr).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [finrank_span_singleton hw] at h4
  unfold Matrix.rank
  omega

theorem steps_none {A : Quad p n} (h : pivot A = none) (k : ℕ) : steps k A = [] := by
  cases k <;> simp [steps, h]

theorem steps_some {A : Quad p n} {v : Form p n} (h : pivot A = some v) (k : ℕ) :
    steps (k + 1) A = ((v ⬝ᵥ A *ᵥ v)⁻¹, A *ᵥ v) :: steps k (lower A v) := by
  simp [steps, h]

/-- With fuel at least the rank, the loop ends by itself. -/
theorem steps_of_rank (hp : p ≠ 2) (k : ℕ) : ∀ {A : Quad p n}, A.IsSymm → A.rank ≤ k →
    (∀ k', A.rank ≤ k' → steps k' A = steps k A) ∧ (steps k A).length = A.rank ∧
      ∀ a, ((steps k A).map fun x => x.1 * (x.2 ⬝ᵥ a) ^ 2).sum = a ⬝ᵥ A *ᵥ a := by
  induction k with
  | zero =>
    intro A hA hk
    cases h : pivot A with
    | none =>
      obtain rfl := (pivot_none_iff hp hA).1 h
      simp [steps_none h]
    | some v => have := lower_rank hA (pivot_ne h); omega
  | succ k ih =>
    intro A hA hk
    cases h : pivot A with
    | none =>
      obtain rfl := (pivot_none_iff hp hA).1 h
      simp [steps_none h]
    | some v =>
      have hr := lower_rank hA (pivot_ne h)
      obtain ⟨h1, h2, h3⟩ := ih (lower_symm hA v) (by omega)
      refine ⟨fun k' hk' => ?_, ?_, fun a => ?_⟩
      · obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        rw [steps_some h, steps_some h, h1 k'' (by omega)]
      · rw [steps_some h, List.length_cons, h2, hr]
      · rw [steps_some h, List.map_cons, List.sum_cons, h3, lower_quad hA v a]

theorem steps_length (hp : p ≠ 2) {A : Quad p n} (hA : A.IsSymm) : (steps n A).length = A.rank :=
  (steps_of_rank hp n hA (rank_le_width A)).2.1

theorem steps_sum (hp : p ≠ 2) {A : Quad p n} (hA : A.IsSymm) (a : Form p n) :
    ((steps n A).map fun x => x.1 * (x.2 ⬝ᵥ a) ^ 2).sum = a ⬝ᵥ A *ᵥ a :=
  (steps_of_rank hp n hA (rank_le_width A)).2.2 a

theorem ruleClaim : RuleClaim := fun _ n _ A hp hA =>
  ⟨pivot_none_iff hp hA, fun v h => ⟨lower_symm hA v, lower_rank hA (pivot_ne h), lower_quad hA v⟩,
    fun k hk => (steps_of_rank hp n hA (rank_le_width A)).1 k ((rank_le_width A).trans hk),
    steps_length hp hA, rank_le_width A, steps_sum hp hA⟩

end Glaze.Menu

end
