import LowerBounds.FewVectors.Witness.Pieces
/-! # The projection on the top eigenspace of the Johnson scheme meets the premises -/
noncomputable section
namespace LowerBounds.FewVectors.Witness
open Finset Module Matrix WithLp
open scoped InnerProductSpace

variable {N T m q : ℕ}

/-- The functions of the `m`-subsets of `y` that sum to 0 over the `m`-subsets of each set of `m + 1` in `y`. For `|y| ≤ 2 m` they
are the top eigenspace of the Johnson scheme on these subsets, and for `|y| = m` they are all functions. -/
def top (y : Sets N q) : Submodule ℝ (EuclideanSpace ℝ (Sets N m)) where
  carrier := {f | (∀ x : Sets N m, ¬x.1 ⊆ y.1 → f x = 0) ∧
    ∀ z : Sets N (m + 1), z.1 ⊆ y.1 → ∑ x : Sets N m with x.1 ⊆ z.1, f x = 0}
  add_mem' hf hg := ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx], fun z hz => by simp [sum_add_distrib, hf.2 z hz, hg.2 z hz]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' c f hf := ⟨fun x hx => by simp [hf.1 x hx], fun z hz => by simp [← mul_sum, hf.2 z hz]⟩

/-- The matrix of the orthogonal projection on `V`. -/
def matrix (V : Submodule ℝ (EuclideanSpace ℝ (Sets N m))) : Matrix (Sets N m) (Sets N m) ℝ :=
  of fun x x' => V.starProjection (EuclideanSpace.single x' 1) x

theorem projects_matrix (y : Sets N q) {V : Submodule ℝ (EuclideanSpace ℝ (Sets N m))}
    (hV : ∀ f ∈ V, ∀ x : Sets N m, ¬x.1 ⊆ y.1 → f x = 0) : Projects y (matrix V) := by
  have e (x x') : matrix V x x' = ⟪EuclideanSpace.single x 1, V.starProjection (EuclideanSpace.single x' 1)⟫_ℝ := by
    simp [matrix, EuclideanSpace.inner_single_left]
  have sym (x x') : matrix V x' x = matrix V x x' := by
    rw [e, e, ← V.inner_starProjection_left_eq_right, real_inner_comm]
  refine ⟨by ext x x'; simp [sym], ?_, fun x x' h => by_contra fun hx => h (hV _ (V.starProjection_apply_mem _) x hx)⟩
  ext x x'
  rw [mul_apply, e x x', ← V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem (EuclideanSpace.single x' 1)),
    ← V.inner_starProjection_left_eq_right, PiLp.inner_apply]
  exact sum_congr rfl fun z _ => by rw [← sym]; simp [matrix, mul_comm]

theorem trace_matrix (V : Submodule ℝ (EuclideanSpace ℝ (Sets N m))) : ∑ x, matrix V x x = finrank ℝ V := by
  rw [← sum_proj (EuclideanSpace.basisFun (Sets N m) ℝ) V]
  exact sum_congr rfl fun x _ => by simp [← form_proj, form, matrix, EuclideanSpace.inner_single_left]

theorem top_pos (hq : m ≤ q) (hq' : q ≤ 2 * m) (y : Sets N q) : 0 < finrank ℝ (top (m := m) y) := by
  let A := {x : Sets N m // x.1 ⊆ y.1}
  let B := {z : Sets N (m + 1) // z.1 ⊆ y.1}
  let up : (A → ℝ) →ₗ[ℝ] B → ℝ := (of fun (z : B) (x : A) => if x.1.1 ⊆ z.1.1 then (1 : ℝ) else 0).mulVecLin
  have lt : finrank ℝ (B → ℝ) < finrank ℝ (A → ℝ) := by
    rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_subtype, card_subsets,
      card_subsets, y.2]
    have a := Nat.choose_succ_right_eq q m
    have b := Nat.choose_pos hq
    have c : q - m < m + 1 := by omega
    by_contra h
    nlinarith [Nat.mul_le_mul_right (m + 1) (not_lt.1 h), Nat.mul_lt_mul_of_pos_left c b]
  obtain ⟨g, hg, ne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := up) lt)
  let f : EuclideanSpace ℝ (Sets N m) := toLp 2 fun x => if h : x.1 ⊆ y.1 then g ⟨x, h⟩ else 0
  have mem : f ∈ top y := ⟨fun x hx => dif_neg hx, fun z hz => by
    have := congrFun hg ⟨z, hz⟩
    simp only [up, mulVecLin_apply, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, Pi.zero_apply] at this
    rw [← this, sum_filter, ← sum_subset (subset_univ {x : Sets N m | x.1 ⊆ y.1}) fun x _ hx => by
      simp [f, show ¬x.1 ⊆ y.1 by simpa using hx], sum_subtype (p := fun x : Sets N m => x.1 ⊆ y.1) _ (by simp)]
    exact sum_congr rfl fun x _ => by simp [f, x.2]⟩
  refine Nat.pos_of_ne_zero fun h => ne (funext fun x => ?_)
  rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at mem
  simpa [f, x.2] using congrArg (fun v : EuclideanSpace ℝ (Sets N m) => v x.1) mem

/-- **Witness.** For each `m ≤ q ≤ min(2 m, N)`, the projections on the top eigenspaces of the Johnson schemes meet
`Projects`, and on independent replicated pieces they have `π > 0`. -/
theorem johnson (hT : 1 ≤ T) (hN : T ≤ N) (hm : m = N - T + 1) (hq : m ≤ q) (hq' : q ≤ 2 * m) (hqN : q ≤ N) :
    (∀ y : Sets N q, Projects y (matrix (top (m := m) y))) ∧
      ∃ (s : Sharing ℝ (EuclideanSpace ℝ (Option (Sets N m))) N T) (e : _) (ψ : Sets N m → _), 0 < s.hidden ∧ s.Lacks e ψ ∧
        0 < meanTrace fun y : Sets N q => state q ψ (matrix (top y)) := by
  refine ⟨fun y => projects_matrix y fun f hf => hf.1, pieces hm false, 0, tilt 1 0,
    one_pos.trans_le (pieces_hidden hT hN hm _), fun x => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := tilt_lacks hm 1 x
    exact ⟨a.trans_le (by norm_num), b, Submodule.mem_sup_left c⟩
  · have := sets_nonempty hqN
    refine div_pos (sum_pos (fun y _ => ?_) univ_nonempty) (by exact_mod_cast Nat.choose_pos hqN)
    have e : (state q (tilt 1 0) (matrix (top (m := m) y))).trace ℝ _ = (q.choose m : ℝ)⁻¹ * finrank ℝ (top (m := m) y) := by
      simp [state, InnerProductSpace.trace_rankOne, tilt_zero, EuclideanSpace.inner_single_left, ← trace_matrix]
    rw [e]
    exact mul_pos (inv_pos.2 (by exact_mod_cast Nat.choose_pos hq)) (by exact_mod_cast top_pos hq hq' y)

end LowerBounds.FewVectors.Witness
